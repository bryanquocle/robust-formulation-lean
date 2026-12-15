import RobustFormulation.RobustLP

/-!
# Coupled mass-closure uncertainty (SPEC.md §7, Phase 4)

v1 (`BoxRobust`, `RobustLP`) lets every COA interval move independently, so a beef lot can sit
at 22% fat, 64% moisture and 18% protein at once (104% of its mass). Phase 4 adds per-ingredient
mass closure `fat + moisture + protein + salt ≤ 1` (`Comp.InCoupledBox`) and replaces the
worst-case upper endpoint with the exact Lagrangian bound

  `coupledUpper k ing = min (upper k ing) (1 + upper (k - 1) ing)`.

Lower-bound rows are unchanged: their coefficients are `≥ 0`, so the minimum sits at the lower
corner, which is mass-closed whenever `checkCoupledLineValid` holds. This module is additive;
every v1 module is unchanged.
-/

namespace RobustFormulation

/-! ## Coupled realizations and the non-emptiness guard -/

/-- Mass closure of one realized composition. -/
def Comp.MassClosed (c : Comp) : Prop := c.fat + c.moisture + c.protein + c.salt ≤ 1

/-- A composition inside the COA box that also closes on mass. -/
def Comp.InCoupledBox (c : Comp) (ing : IngredientBox) : Prop := c.InBox ing ∧ c.MassClosed

/-- `r` assigns each blend line, in order, a mass-closed composition inside its COA box. -/
def RealizesCoupled : Blend → List Comp → Prop
  | [], [] => True
  | l :: ls, c :: cs => c.InCoupledBox l.1 ∧ RealizesCoupled ls cs
  | _, _ => False

theorem RealizesCoupled.realizes : ∀ {b : Blend} {r : List Comp}, RealizesCoupled b r → Realizes b r
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [RealizesCoupled] at h
  | _ :: _, [], h => by simp [RealizesCoupled] at h
  | _ :: _, _ :: _, h => ⟨h.1.1, RealizesCoupled.realizes h.2⟩

/-- v1 line validity plus `fat.lo + moisture.lo + protein.lo + salt.lo ≤ 1`, so the coupled box
    contains at least its lower corner. -/
def checkCoupledLineValid (l : IngredientBox × Rat) : Bool :=
  checkLineValid l &&
    decide (l.1.fat.lo + l.1.moisture.lo + l.1.protein.lo + l.1.salt.lo ≤ 1)

/-- Same as `checkValid`, with `checkCoupledLineValid` on every line. -/
def checkCoupledValid (lim : FSISLimits) (b : Blend) : Bool :=
  checkYieldGuard lim.cookYield && checkLimitsValid lim && b.all checkCoupledLineValid &&
  checkDuplicatesConsistent b && decide (weightSum b = 1)

theorem checkCoupledValid_yieldGuard {lim : FSISLimits} {b : Blend}
    (h : checkCoupledValid lim b = true) :
    0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1 := by
  simp only [checkCoupledValid, Bool.and_eq_true] at h
  exact checkYieldGuard_sound _ h.1.1.1.1

theorem checkCoupledValid_weights {lim : FSISLimits} {b : Blend}
    (h : checkCoupledValid lim b = true) : WeightsNonneg b ∧ weightSum b = 1 := by
  simp only [checkCoupledValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun l hl => ?_, h.2⟩
  have := h.1.1.2 l hl
  simp only [checkCoupledLineValid, checkLineValid, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

/-- The lower corner of the COA box. -/
def lowerCorner (ing : IngredientBox) : Comp :=
  ⟨ing.fat.lo, ing.moisture.lo, ing.protein.lo, ing.salt.lo⟩

/-- **Non-vacuity:** a line passing `checkCoupledLineValid` has a non-empty coupled box. -/
theorem checkCoupledLineValid_nonempty {l : IngredientBox × Rat}
    (h : checkCoupledLineValid l = true) : (lowerCorner l.1).InCoupledBox l.1 := by
  simp only [checkCoupledLineValid, checkLineValid, checkUnitInterval, Bool.and_eq_true,
    decide_eq_true_eq] at h
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;>
    simp only [lowerCorner, Comp.MassClosed] <;> grind

theorem checkCoupledValid_nonempty {lim : FSISLimits} {b : Blend}
    (h : checkCoupledValid lim b = true) : ∀ l ∈ b, ∃ c : Comp, c.InCoupledBox l.1 := by
  simp only [checkCoupledValid, Bool.and_eq_true, List.all_eq_true] at h
  intro l hl
  exact ⟨_, checkCoupledLineValid_nonempty (h.1.1.2 l hl)⟩

/-! ## Exact Lagrangian-dual upper bound -/

/-- `k - 1`, coefficient by coefficient. -/
def LinCoeff.subOne (k : LinCoeff) : LinCoeff := ⟨k.f - 1, k.w - 1, k.p - 1, k.s - 1⟩

/-- Upper bound of `k` over the coupled box: the Lagrangian dual bound with multipliers
    `λ = 0` and `λ = 1` on mass closure `f + w + p + s ≤ 1`.

    **Scope (P4-06).** *Soundness* is universal: for every `k` and every composition in the
    coupled box, `k.eval c ≤ k.coupledUpper ing` (`eval_le_coupledUpper`; no assumption on the
    coefficients). *Exactness* (the bound equals the supremum over the coupled box) holds when
    every coefficient is in `{-4, 0, 1}`, which covers all 22 canonical FSIS rows; it is stated
    in SPEC.md §7 and not proved in Lean. For other magnitudes the bound can be conservative:
    `k = ⟨0, 0, 0, 2⟩` on a box with moisture `[1/10, 1/10]`, salt `[0, 1]` gives `19/10`
    against a true supremum of `9/5` (`Phase4Regressions`, P4-06). -/
def LinCoeff.coupledUpper (k : LinCoeff) (ing : IngredientBox) : Rat :=
  min (k.upper ing) (1 + k.subOne.upper ing)

theorem LinCoeff.eval_eq_mass_add_subOne (k : LinCoeff) (c : Comp) :
    k.eval c = c.fat + c.moisture + c.protein + c.salt + k.subOne.eval c := by
  simp only [LinCoeff.eval, LinCoeff.subOne]; grind

theorem LinCoeff.eval_le_coupledUpper (k : LinCoeff) {c : Comp} {ing : IngredientBox}
    (h : c.InCoupledBox ing) : k.eval c ≤ k.coupledUpper ing := by
  have h0 := k.eval_le_upper h.1
  have h1 := k.subOne.eval_le_upper h.1
  have he := k.eval_eq_mass_add_subOne c
  have hm : c.fat + c.moisture + c.protein + c.salt ≤ 1 := h.2
  unfold LinCoeff.coupledUpper
  grind

/-- The coupled bound never exceeds the v1 box bound. -/
theorem LinCoeff.coupledUpper_le_upper (k : LinCoeff) (ing : IngredientBox) :
    k.coupledUpper ing ≤ k.upper ing := by
  unfold LinCoeff.coupledUpper; grind

/-- Worst-case raw-batch total over the coupled box. -/
def coupledUpperSum (κ : IngredientBox → LinCoeff) : Blend → Rat
  | [] => 0
  | (ing, x) :: ls => x * (κ ing).coupledUpper ing + coupledUpperSum κ ls

theorem realSum_le_coupledUpperSum (κ : IngredientBox → LinCoeff) :
    ∀ (b : Blend) (r : List Comp), WeightsNonneg b → RealizesCoupled b r →
      realSum κ b r ≤ coupledUpperSum κ b
  | [], [], _, _ => by simp only [realSum, coupledUpperSum]; grind
  | [], _ :: _, _, hr => by simp [RealizesCoupled] at hr
  | _ :: _, [], _, hr => by simp [RealizesCoupled] at hr
  | (ing, x) :: ls, c :: cs, hw, hr => by
      have hx : 0 ≤ x := hw (ing, x) (by simp)
      have hls : WeightsNonneg ls := fun l hl => hw l (by simp [hl])
      have ih := realSum_le_coupledUpperSum κ ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left ((κ ing).eval_le_coupledUpper hr.1) hx
      simp only [realSum, coupledUpperSum]
      grind

theorem coupledUpperSum_le_upperSum (κ : IngredientBox → LinCoeff) :
    ∀ (b : Blend), WeightsNonneg b → coupledUpperSum κ b ≤ upperSum κ b
  | [], _ => by simp only [coupledUpperSum, upperSum]; grind
  | (ing, x) :: ls, hw => by
      have hx : 0 ≤ x := hw (ing, x) (by simp)
      have hls : WeightsNonneg ls := fun l hl => hw l (by simp [hl])
      have ih := coupledUpperSum_le_upperSum κ ls hls
      have h1 := Rat.mul_le_mul_of_nonneg_left ((κ ing).coupledUpper_le_upper ing) hx
      simp only [coupledUpperSum, upperSum]
      grind

theorem coupledUpperSum_eq_linSum (κ : IngredientBox → LinCoeff) (b : Blend) :
    coupledUpperSum κ b = linSum (fun ing => (κ ing).coupledUpper ing) b := by
  induction b with
  | nil => rfl
  | cons l ls ih => obtain ⟨ing, x⟩ := l; simp only [coupledUpperSum, linSum]; rw [ih]

/-! ## Coupled endpoints and `coupledRobust` -/

/-- `RobustEndpoints` with `coupledUpperSum` on the fat, branch 1, branch 2 and salt-max rows.
    Lower rows (protein, salt minimum, shrink) are unchanged. -/
structure CoupledEndpoints (lim : FSISLimits) (b : Blend) : Prop where
  yieldPos : 0 < lim.cookYield.lo
  yieldLeHi : lim.cookYield.lo ≤ lim.cookYield.hi
  yieldHiLeOne : lim.cookYield.hi ≤ 1
  weightsNonneg : WeightsNonneg b
  weightSumOne : weightSum b = 1
  meat : lim.minSkeletalMeat ≤ roleSum .skeletalMeat b
  poultry : roleSum .poultryMeat b ≤ lim.maxPoultryExclWater * (1 - roleSum .waterIce b)
  seasoning : roleSum .seasoning b = lim.seasoningTarget
  spi : AffineUpper (roleSum .binderSPI b) 0 lim.maxFinishedSPI lim.cookYield
  fat : AffineUpper (coupledUpperSum fatK b) 0 lim.maxFat lim.cookYield
  branch1 : AffineUpper (coupledUpperSum branch1K b) 1 (lim.maxFatPlusAddedWater - 1)
    lim.cookYield
  branch2 : AffineUpper (coupledUpperSum branch2K b) 1
    (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) lim.cookYield
  protein : AffineLower (lowerSum proteinK b) 0 lim.minProtein lim.cookYield
  saltLo : AffineLower (lowerSum saltK b) 0 lim.minSalt lim.cookYield
  saltHi : AffineUpper (coupledUpperSum saltK b) 0 lim.maxSalt lim.cookYield
  shrink : AffineLower (lowerSum moistureK b) 1 (-1) lim.cookYield

theorem AffineUpper.mono {v v' α β : Rat} {iv : Interval} (h : AffineUpper v α β iv)
    (hv : v' ≤ v) : AffineUpper v' α β iv := by
  unfold AffineUpper at *; grind

/-- Every v1 robust blend is coupled-robust (the coupled model is a relaxation). -/
theorem coupledEndpoints_of_robust {lim : FSISLimits} {b : Blend} (h : RobustEndpoints lim b) :
    CoupledEndpoints lim b :=
  have hw := h.weightsNonneg
  { yieldPos := h.yieldPos, yieldLeHi := h.yieldLeHi, yieldHiLeOne := h.yieldHiLeOne,
    weightsNonneg := hw, weightSumOne := h.weightSumOne, meat := h.meat, poultry := h.poultry,
    seasoning := h.seasoning, spi := h.spi,
    fat := h.fat.mono (coupledUpperSum_le_upperSum _ b hw),
    branch1 := h.branch1.mono (coupledUpperSum_le_upperSum _ b hw),
    branch2 := h.branch2.mono (coupledUpperSum_le_upperSum _ b hw),
    protein := h.protein, saltLo := h.saltLo,
    saltHi := h.saltHi.mono (coupledUpperSum_le_upperSum _ b hw), shrink := h.shrink }

/-- **CoupledRobust** (SPEC.md §7.3). The coupled endpoint conditions imply finished-product
    compliance for every mass-closed realization inside the COA box and every cook yield in
    `[Y_lo, Y_hi]`, under both 9 CFR 318.22(b) added-water branches. -/
theorem coupledRobust {lim : FSISLimits} {b : Blend} (hE : CoupledEndpoints lim b) :
    ∀ (r : List Comp) (Y : Rat), RealizesCoupled b r → inInterval Y lim.cookYield →
      Compliant lim b r Y := by
  intro r Y hrc hY
  have hr := hrc.realizes
  have hYpos : 0 < Y := by have := hE.yieldPos; have := hY.1; grind
  have hw := hE.weightsNonneg
  have hF := realSum_le_coupledUpperSum fatK b r hw hrc
  have hB1 := realSum_le_coupledUpperSum branch1K b r hw hrc
  have hB2 := realSum_le_coupledUpperSum branch2K b r hw hrc
  have hP := lowerSum_le_realSum proteinK b r hw hr
  have hSlo := lowerSum_le_realSum saltK b r hw hr
  have hShi := realSum_le_coupledUpperSum saltK b r hw hrc
  have hWlo := lowerSum_le_realSum moistureK b r hw hr
  have eW := hE.shrink.at hY
  have eSPI := hE.spi.at hY
  have eF := hE.fat.at hY
  have eB1 := hE.branch1.at hY
  have eB2 := hE.branch2.at hY
  have eP := hE.protein.at hY
  have eSlo := hE.saltLo.at hY
  have eShi := hE.saltHi.at hY
  have lin1 := realSum_branch1 b r
  have lin2 := realSum_branch2 b r
  have hsplit := realSum_protein_split b r
  simp only [Compliant, addedWater318]
  generalize realSum fatK b r = F at *
  generalize realSum moistureK b r = W at *
  generalize realSum proteinK b r = P at *
  generalize realSum group2ProteinK b r = P2 at *
  generalize realSum nonGroup2ProteinK b r = P1 at *
  generalize realSum saltK b r = S at *
  generalize realSum branch1K b r = B1 at *
  generalize realSum branch2K b r = B2 at *
  refine ⟨hw, hE.weightSumOne, hE.meat, hE.poultry, hE.seasoning, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_le_of_le_mul hYpos (by grind)
  · exact div_le_of_le_mul hYpos (by grind)
  · have hinv : Y * Y⁻¹ = 1 := Rat.mul_inv_cancel Y (by grind)
    split
    · have hA : F + (W - (1 - Y)) - 4 * P ≤ lim.maxFatPlusAddedWater * Y := by grind
      have hd := div_le_of_le_mul hYpos hA
      simp only [Rat.div_def] at *
      grind
    · have hA : F + (W - (1 - Y)) - 4 * (P - P2) ≤
          (lim.maxFatPlusAddedWater + 4 * lim.group2Allowance) * Y := by grind
      have hd := div_le_of_le_mul hYpos hA
      simp only [Rat.div_def] at *
      grind
  · exact le_div_of_mul_le hYpos (by grind)
  · exact le_div_of_mul_le hYpos (by grind)
  · exact div_le_of_le_mul hYpos (by grind)
  · grind

/-! ## Coupled checker and verdict -/

/-- Computable coupled robust check: coupled input validity plus every coupled endpoint. -/
def checkCoupledRobust (lim : FSISLimits) (b : Blend) : Bool :=
  let Y := lim.cookYield
  checkCoupledValid lim b &&
  decide (lim.minSkeletalMeat ≤ roleSum .skeletalMeat b) &&
  decide (roleSum .poultryMeat b ≤ lim.maxPoultryExclWater * (1 - roleSum .waterIce b)) &&
  decide (roleSum .seasoning b = lim.seasoningTarget) &&
  affineUpperB (roleSum .binderSPI b) 0 lim.maxFinishedSPI Y &&
  affineUpperB (coupledUpperSum fatK b) 0 lim.maxFat Y &&
  affineUpperB (coupledUpperSum branch1K b) 1 (lim.maxFatPlusAddedWater - 1) Y &&
  affineUpperB (coupledUpperSum branch2K b) 1
    (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) Y &&
  affineLowerB (lowerSum proteinK b) 0 lim.minProtein Y &&
  affineLowerB (lowerSum saltK b) 0 lim.minSalt Y &&
  affineUpperB (coupledUpperSum saltK b) 0 lim.maxSalt Y &&
  affineLowerB (lowerSum moistureK b) 1 (-1) Y

theorem checkCoupledRobust_endpoints {lim : FSISLimits} {b : Blend}
    (h : checkCoupledRobust lim b = true) : CoupledEndpoints lim b := by
  simp only [checkCoupledRobust, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hmeat⟩, hpoul⟩, hseas⟩, hspi⟩, hfat⟩, hb1⟩, hb2⟩, hp⟩, hslo⟩, hshi⟩,
    hshr⟩ := h
  have hw := checkCoupledValid_weights hv
  have hg := checkCoupledValid_yieldGuard hv
  exact
    { yieldPos := hg.1
      yieldLeHi := hg.2.1
      yieldHiLeOne := hg.2.2
      weightsNonneg := hw.1
      weightSumOne := hw.2
      meat := hmeat
      poultry := hpoul
      seasoning := hseas
      spi := affineUpperB_sound hspi
      fat := affineUpperB_sound hfat
      branch1 := affineUpperB_sound hb1
      branch2 := affineUpperB_sound hb2
      protein := affineLowerB_sound hp
      saltLo := affineLowerB_sound hslo
      saltHi := affineUpperB_sound hshi
      shrink := affineLowerB_sound hshr }

/-- **Coupled checker soundness:** `checkCoupledRobust = true` proves finished-product
    compliance for every mass-closed realization in the COA box and every yield in range. -/
theorem checkCoupledRobust_sound {lim : FSISLimits} {b : Blend}
    (h : checkCoupledRobust lim b = true) :
    ∀ (r : List Comp) (Y : Rat), RealizesCoupled b r → inInterval Y lim.cookYield →
      Compliant lim b r Y :=
  coupledRobust (checkCoupledRobust_endpoints h)

/-- `invalid` if coupled validity fails, `verified` if the coupled check passes, otherwise
    `indeterminate`. `infeasible` needs a Farkas ray (`evaluateCoupledWithFarkas`). -/
def evaluateCoupled (lim : FSISLimits) (b : Blend) : Verdict :=
  if checkCoupledValid lim b = false then .invalid
  else if checkCoupledRobust lim b = true then .verified
  else .indeterminate

theorem evaluateCoupled_verified_sound {lim : FSISLimits} {b : Blend}
    (h : evaluateCoupled lim b = .verified) :
    ∀ (r : List Comp) (Y : Rat), RealizesCoupled b r → inInterval Y lim.cookYield →
      Compliant lim b r Y := by
  apply checkCoupledRobust_sound
  unfold evaluateCoupled at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateCoupled_invalid_iff {lim : FSISLimits} {b : Blend} :
    evaluateCoupled lim b = .invalid ↔ checkCoupledValid lim b = false := by
  unfold evaluateCoupled
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> cases h
  · intro h
    simp [h]

/-- Coupled finished-product compliance for every mass-closed realization and every yield. -/
def CoupledCompliant (lim : FSISLimits) (b : Blend) : Prop :=
  ∀ (r : List Comp) (Y : Rat), RealizesCoupled b r → inInterval Y lim.cookYield →
    Compliant lim b r Y

/-! ## Frozen Phase 4 benchmark (P4-03, mirrors v1 RT-05) -/

/-- Coupled robust check bound to the frozen `defaultFSISLimits`; callers cannot swap limits. -/
def checkFrozenCoupledBenchmark (b : Blend) : Bool := checkCoupledRobust defaultFSISLimits b

/-- Coupled verdict bound to the frozen `defaultFSISLimits`. -/
def evaluateFrozenCoupledBenchmark (b : Blend) : Verdict := evaluateCoupled defaultFSISLimits b

theorem checkFrozenCoupledBenchmark_sound (b : Blend) :
    checkFrozenCoupledBenchmark b = true → CoupledCompliant defaultFSISLimits b :=
  fun h => checkCoupledRobust_sound h

theorem evaluateFrozenCoupledBenchmark_verified_sound (b : Blend) :
    evaluateFrozenCoupledBenchmark b = .verified → CoupledCompliant defaultFSISLimits b :=
  fun h => evaluateCoupled_verified_sound h

theorem evaluateCoupled_ne_infeasible (lim : FSISLimits) (b : Blend) :
    evaluateCoupled lim b ≠ .infeasible := by
  unfold evaluateCoupled
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

/-! ## Canonical coupled LP and bridges -/

/-- Row `i` of the coupled LP: `robustRow` with `coupledUpper` on rows 8–13 and 18–19. -/
def coupledRow (lim : FSISLimits) : Nat → (IngredientBox → Rat) × Rat
  | 0 => (fun _ => 1, 1)
  | 1 => (fun _ => -1, -1)
  | 2 => (roleInd .skeletalMeat, lim.minSkeletalMeat)
  | 3 => (fun ing => -roleInd .poultryMeat ing + -lim.maxPoultryExclWater * roleInd .waterIce ing,
          -lim.maxPoultryExclWater)
  | 4 => (roleInd .seasoning, lim.seasoningTarget)
  | 5 => (fun ing => -roleInd .seasoning ing, -lim.seasoningTarget)
  | 6 => (fun ing => -roleInd .binderSPI ing, -(0 + lim.maxFinishedSPI * lim.cookYield.lo))
  | 7 => (fun ing => -roleInd .binderSPI ing, -(0 + lim.maxFinishedSPI * lim.cookYield.hi))
  | 8 => (fun ing => -(fatK ing).coupledUpper ing, -(0 + lim.maxFat * lim.cookYield.lo))
  | 9 => (fun ing => -(fatK ing).coupledUpper ing, -(0 + lim.maxFat * lim.cookYield.hi))
  | 10 => (fun ing => -(branch1K ing).coupledUpper ing,
           -(1 + (lim.maxFatPlusAddedWater - 1) * lim.cookYield.lo))
  | 11 => (fun ing => -(branch1K ing).coupledUpper ing,
           -(1 + (lim.maxFatPlusAddedWater - 1) * lim.cookYield.hi))
  | 12 => (fun ing => -(branch2K ing).coupledUpper ing,
           -(1 + (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) * lim.cookYield.lo))
  | 13 => (fun ing => -(branch2K ing).coupledUpper ing,
           -(1 + (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) * lim.cookYield.hi))
  | 14 => (fun ing => (proteinK ing).lower ing, 0 + lim.minProtein * lim.cookYield.lo)
  | 15 => (fun ing => (proteinK ing).lower ing, 0 + lim.minProtein * lim.cookYield.hi)
  | 16 => (fun ing => (saltK ing).lower ing, 0 + lim.minSalt * lim.cookYield.lo)
  | 17 => (fun ing => (saltK ing).lower ing, 0 + lim.minSalt * lim.cookYield.hi)
  | 18 => (fun ing => -(saltK ing).coupledUpper ing, -(0 + lim.maxSalt * lim.cookYield.lo))
  | 19 => (fun ing => -(saltK ing).coupledUpper ing, -(0 + lim.maxSalt * lim.cookYield.hi))
  | 20 => (fun ing => (moistureK ing).lower ing, 1 + -1 * lim.cookYield.lo)
  | 21 => (fun ing => (moistureK ing).lower ing, 1 + -1 * lim.cookYield.hi)
  | _ => (fun _ => 0, 0)

/-- Every canonical coupled row holds for blend `b`. -/
def CoupledRowsHold (lim : FSISLimits) (b : Blend) : Prop :=
  ∀ i < robustM, (coupledRow lim i).2 ≤ linSum (coupledRow lim i).1 b

theorem coupledEndpoints_of_rows {lim : FSISLimits} {b : Blend}
    (hg : 0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1)
    (hw : WeightsNonneg b) (h : CoupledRowsHold lim b) : CoupledEndpoints lim b := by
  have r0 := h 0 (by decide); have r1 := h 1 (by decide); have r2 := h 2 (by decide)
  have r3 := h 3 (by decide); have r4 := h 4 (by decide); have r5 := h 5 (by decide)
  have r6 := h 6 (by decide); have r7 := h 7 (by decide); have r8 := h 8 (by decide)
  have r9 := h 9 (by decide); have r10 := h 10 (by decide); have r11 := h 11 (by decide)
  have r12 := h 12 (by decide); have r13 := h 13 (by decide); have r14 := h 14 (by decide)
  have r15 := h 15 (by decide); have r16 := h 16 (by decide); have r17 := h 17 (by decide)
  have r18 := h 18 (by decide); have r19 := h 19 (by decide); have r20 := h 20 (by decide)
  have r21 := h 21 (by decide)
  simp only [coupledRow, linSum_add, linSum_neg, linSum_smul] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21
  refine
    { yieldPos := hg.1, yieldLeHi := hg.2.1, yieldHiLeOne := hg.2.2, weightsNonneg := hw,
      weightSumOne := ?_, meat := ?_, poultry := ?_, seasoning := ?_, spi := ?_, fat := ?_,
      branch1 := ?_, branch2 := ?_, protein := ?_, saltLo := ?_, saltHi := ?_, shrink := ?_ }
  all_goals
    simp only [AffineUpper, AffineLower, roleSum_eq_linSum, weightSum_eq_linSum,
      coupledUpperSum_eq_linSum, lowerSum_eq_linSum]
    grind

theorem coupledRows_of_endpoints {lim : FSISLimits} {b : Blend} (h : CoupledEndpoints lim b) :
    CoupledRowsHold lim b := by
  have e1 := h.weightSumOne; have e2 := h.meat; have e3 := h.poultry; have e4 := h.seasoning
  have e5 := h.spi; have e6 := h.fat; have e7 := h.branch1; have e8 := h.branch2
  have e9 := h.protein; have e10 := h.saltLo; have e11 := h.saltHi; have e12 := h.shrink
  simp only [AffineUpper, AffineLower, roleSum_eq_linSum, weightSum_eq_linSum,
    coupledUpperSum_eq_linSum, lowerSum_eq_linSum] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ =>
      simp only [coupledRow, linSum_add, linSum_neg, linSum_smul]
      grind
  | n + 22, hn => exact absurd hn (by simp only [robustM]; omega)

/-- **Canonical coupled robust LP** built from `lim` and the ingredient list, in exact `Rat`. -/
def buildCoupledRobustLP (lim : FSISLimits) (ings : List IngredientBox) : LPData where
  m := robustM
  n := ings.length
  A := fun i j => rowOf (coupledRow lim i).1 ings j
  b := fun i => (coupledRow lim i).2
  c := rowOf (fun ing => ing.costPerKg) ings

theorem mulVec_buildCoupledRobustLP (lim : FSISLimits) (ings : List IngredientBox) (x : Vec)
    (i : Nat) :
    mulVec (buildCoupledRobustLP lim ings).A (buildCoupledRobustLP lim ings).n x i =
      linSum (coupledRow lim i).1 (blendOf ings x) := by
  rw [linSum_blendOf]; rfl

/-- **Bridge (feasible ⇒ coupled endpoints).** -/
theorem coupledRobustLP_feasible_endpoints {lim : FSISLimits} {ings : List IngredientBox}
    {x : Vec}
    (hg : 0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1)
    (hx : ∀ j < (buildCoupledRobustLP lim ings).n, 0 ≤ x j)
    (hAx : ∀ i < (buildCoupledRobustLP lim ings).m,
      (buildCoupledRobustLP lim ings).b i ≤
        mulVec (buildCoupledRobustLP lim ings).A (buildCoupledRobustLP lim ings).n x i) :
    CoupledEndpoints lim (blendOf ings x) := by
  apply coupledEndpoints_of_rows hg (weightsNonneg_blendOf ings x hx)
  intro i hi
  have := hAx i hi
  rw [mulVec_buildCoupledRobustLP] at this
  exact this

/-- **Bridge (coupled endpoints ⇒ feasible).** -/
theorem coupledRobustLP_of_endpoints {lim : FSISLimits} {ings : List IngredientBox} {x : Vec}
    (h : CoupledEndpoints lim (blendOf ings x)) :
    (∀ j < (buildCoupledRobustLP lim ings).n, 0 ≤ x j) ∧
    ∀ i < (buildCoupledRobustLP lim ings).m,
      (buildCoupledRobustLP lim ings).b i ≤
        mulVec (buildCoupledRobustLP lim ings).A (buildCoupledRobustLP lim ings).n x i := by
  refine ⟨nonneg_of_weightsNonneg_blendOf ings x h.weightsNonneg, fun i hi => ?_⟩
  rw [mulVec_buildCoupledRobustLP]
  exact coupledRows_of_endpoints h i hi

/-- **Bridge (Farkas).** A checked ray on the canonical coupled LP proves no weight vector over
    `ings` meets `CoupledEndpoints lim` (and so none meets the stricter v1 endpoints). -/
theorem coupledRobustLP_farkas_sound {lim : FSISLimits} {ings : List IngredientBox}
    {cert : FarkasCert}
    (h : checkFarkasIneq (buildCoupledRobustLP lim ings).m (buildCoupledRobustLP lim ings).n
      (buildCoupledRobustLP lim ings).A (buildCoupledRobustLP lim ings).b cert = true) :
    ∀ x : Vec, ¬ CoupledEndpoints lim (blendOf ings x) := by
  intro x hE
  exact checkFarkasIneq_sound h ⟨x, coupledRobustLP_of_endpoints hE⟩

/-- Optimal-certificate check bound to the canonical coupled LP; the certified blend must pass
    `checkCoupledValid`. -/
def checkCoupledRobustOptimal (lim : FSISLimits) (ings : List IngredientBox)
    (cert : PrimalDualCert) : Bool :=
  let lp := buildCoupledRobustLP lim ings
  checkCoupledValid lim (blendOf ings (Vec.ofList cert.primal)) &&
    checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkCoupledRobustOptimal_sound {lim : FSISLimits} {ings : List IngredientBox}
    {cert : PrimalDualCert} (h : checkCoupledRobustOptimal lim ings cert = true) :
    CoupledEndpoints lim (blendOf ings (Vec.ofList cert.primal)) ∧
    cert.primalObj = lpCost ings (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, CoupledEndpoints lim (blendOf ings x') →
      lpCost ings (Vec.ofList cert.primal) ≤ lpCost ings x' + cert.epsilon := by
  simp only [checkCoupledRobustOptimal, Bool.and_eq_true] at h
  have hg := checkCoupledValid_yieldGuard h.1
  have hs := checkPrimalDual_sound h.2
  refine ⟨coupledRobustLP_feasible_endpoints hg hs.1 hs.2.1, checkPrimalDual_primalObj h.2, ?_⟩
  intro x' hE'
  have hf := coupledRobustLP_of_endpoints hE'
  exact hs.2.2 x' hf.1 hf.2

/-! ## Four-valued coupled verdict with Farkas -/

/-- `evaluateCoupled` on `blendOf ings xs`, upgraded to `infeasible` by a checked Farkas ray on
    the canonical coupled LP. A weight list whose length differs from `ings` is `.invalid`
    before any blend is built (P4-01), so extra weights cannot be dropped and missing ones
    cannot be zero-padded. -/
def evaluateCoupledWithFarkas (lim : FSISLimits) (ings : List IngredientBox) (xs : List Rat)
    (ray : FarkasCert) : Verdict :=
  if xs.length != ings.length then .invalid
  else
    match evaluateCoupled lim (blendOf ings (Vec.ofList xs)) with
    | .indeterminate =>
        if checkFarkasIneq (buildCoupledRobustLP lim ings).m (buildCoupledRobustLP lim ings).n
            (buildCoupledRobustLP lim ings).A (buildCoupledRobustLP lim ings).b ray then .infeasible
        else .indeterminate
    | v => v

/-- **P4-01:** a weight list of the wrong length is `.invalid`, whatever ray is supplied. -/
theorem evaluateCoupledWithFarkas_length_mismatch
    (lim : FSISLimits) (ings : List IngredientBox) (xs : List Rat) (ray : FarkasCert)
    (hlen : xs.length ≠ ings.length) :
    evaluateCoupledWithFarkas lim ings xs ray = .invalid := by
  unfold evaluateCoupledWithFarkas
  simp [hlen]

/-- Any non-`invalid` verdict from `evaluateCoupledWithFarkas` came from a full-length list. -/
theorem evaluateCoupledWithFarkas_length {lim : FSISLimits} {ings : List IngredientBox}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateCoupledWithFarkas lim ings xs ray ≠ .invalid) :
    xs.length = ings.length := by
  by_cases hl : xs.length = ings.length
  · exact hl
  · exact absurd (evaluateCoupledWithFarkas_length_mismatch lim ings xs ray hl) h

theorem evaluateCoupled_infeasible_sound {lim : FSISLimits} {ings : List IngredientBox}
    {xs : List Rat} {ray : FarkasCert}
    (h : evaluateCoupledWithFarkas lim ings xs ray = .infeasible) :
    (∀ x : Vec, ¬ CoupledEndpoints lim (blendOf ings x)) ∧
    ∀ x : Vec, checkCoupledRobust lim (blendOf ings x) = false := by
  have hF : checkFarkasIneq (buildCoupledRobustLP lim ings).m (buildCoupledRobustLP lim ings).n
      (buildCoupledRobustLP lim ings).A (buildCoupledRobustLP lim ings).b ray = true := by
    unfold evaluateCoupledWithFarkas at h
    split at h
    · cases h
    · split at h
      · split at h
        · assumption
        · cases h
      · exact absurd h (evaluateCoupled_ne_infeasible lim _)
  have hno := coupledRobustLP_farkas_sound hF
  refine ⟨hno, fun x => ?_⟩
  cases hc : checkCoupledRobust lim (blendOf ings x) with
  | false => rfl
  | true => exact absurd (checkCoupledRobust_endpoints hc) (hno x)

theorem evaluateCoupledWithFarkas_verified_sound {lim : FSISLimits} {ings : List IngredientBox}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateCoupledWithFarkas lim ings xs ray = .verified) :
    ∀ (r : List Comp) (Y : Rat), RealizesCoupled (blendOf ings (Vec.ofList xs)) r →
      inInterval Y lim.cookYield → Compliant lim (blendOf ings (Vec.ofList xs)) r Y := by
  apply evaluateCoupled_verified_sound
  unfold evaluateCoupledWithFarkas at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · assumption

/-! ## Coupled Price of Robustness -/

/-- Every nominal composition lies in its own COA box and is mass-closed, one per ingredient. -/
def checkNominalCoupledInBox : List IngredientBox → List Comp → Bool
  | [], [] => true
  | ing :: ings, c :: cs =>
      checkInBox c ing && decide (c.fat + c.moisture + c.protein + c.salt ≤ 1) &&
        checkNominalCoupledInBox ings cs
  | _, _ => false

theorem checkInBox_sound {c : Comp} {ing : IngredientBox} (h : checkInBox c ing = true) :
    c.InBox ing := by
  simp only [checkInBox, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, w1⟩, w2⟩, p1⟩, p2⟩, s1⟩, s2⟩ := h
  exact ⟨⟨f1, f2⟩, ⟨w1, w2⟩, ⟨p1, p2⟩, ⟨s1, s2⟩⟩

/-- Mass-closed in-box nominal compositions are a coupled realization of every blend. -/
theorem checkNominalCoupledInBox_realizes :
    ∀ {ings : List IngredientBox} {noms : List Comp}, checkNominalCoupledInBox ings noms = true →
      ∀ x : Vec, RealizesCoupled (blendOf ings x) noms
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp [checkNominalCoupledInBox] at h
  | _ :: _, [], h, _ => by simp [checkNominalCoupledInBox] at h
  | ing :: ings, c :: cs, h, x => by
      simp only [checkNominalCoupledInBox, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨⟨checkInBox_sound h.1.1, h.1.2⟩,
        checkNominalCoupledInBox_realizes h.2 (fun j => x (j + 1))⟩

/-- Coupled Price-of-Robustness check: mass-closed nominal compositions in their COA boxes,
    nominal yield in the yield interval, both certificates `epsilon = 0`, both optimal on their
    canonical coupled LPs (the nominal LP uses point boxes), both certified blends valid. -/
def checkCoupledPriceOfRobustness (lim : FSISLimits) (ings : List IngredientBox)
    (noms : List Comp) (yNom : Rat) (rob nom : PrimalDualCert) : Bool :=
  checkNominalCoupledInBox ings noms &&
  decide (lim.cookYield.lo ≤ yNom) && decide (yNom ≤ lim.cookYield.hi) &&
  decide (rob.epsilon = 0) && decide (nom.epsilon = 0) &&
  checkCoupledRobustOptimal lim ings rob &&
  checkCoupledRobustOptimal (nominalLimits lim yNom) (nominalIngs ings noms) nom

theorem checkCoupledPriceOfRobustness_sound {lim : FSISLimits} {ings : List IngredientBox}
    {noms : List Comp} {yNom : Rat} {rob nom : PrimalDualCert}
    (h : checkCoupledPriceOfRobustness lim ings noms yNom rob nom = true) :
    (∀ x : Vec, RealizesCoupled (blendOf ings x) noms) ∧ inInterval yNom lim.cookYield ∧
    rob.epsilon = 0 ∧ nom.epsilon = 0 ∧
    CoupledEndpoints lim (blendOf ings (Vec.ofList rob.primal)) ∧
    rob.primalObj = lpCost ings (Vec.ofList rob.primal) ∧
    (∀ x' : Vec, CoupledEndpoints lim (blendOf ings x') →
      lpCost ings (Vec.ofList rob.primal) ≤ lpCost ings x') ∧
    CoupledEndpoints (nominalLimits lim yNom)
      (blendOf (nominalIngs ings noms) (Vec.ofList nom.primal)) ∧
    nom.primalObj = lpCost (nominalIngs ings noms) (Vec.ofList nom.primal) ∧
    (∀ x' : Vec,
      CoupledEndpoints (nominalLimits lim yNom) (blendOf (nominalIngs ings noms) x') →
        lpCost (nominalIngs ings noms) (Vec.ofList nom.primal) ≤
          lpCost (nominalIngs ings noms) x') := by
  simp only [checkCoupledPriceOfRobustness, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hbox, hlo⟩, hhi⟩, her⟩, hen⟩, hr⟩, hn⟩ := h
  have sr := checkCoupledRobustOptimal_sound hr
  have sn := checkCoupledRobustOptimal_sound hn
  refine ⟨checkNominalCoupledInBox_realizes hbox, ⟨hlo, hhi⟩, her, hen, sr.1, sr.2.1, ?_, sn.1,
    sn.2.1, ?_⟩
  · intro x' hx'; have := sr.2.2 x' hx'; rw [her] at this; grind
  · intro x' hx'; have := sn.2.2 x' hx'; rw [hen] at this; grind

end RobustFormulation
