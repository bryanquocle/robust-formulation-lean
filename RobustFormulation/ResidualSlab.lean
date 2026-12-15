import RobustFormulation.SlabCore
import RobustFormulation.CoupledSimplex

/-!
# Two-sided residual slab: FSIS sausage adapter (SPEC.md §8.2, Phase 5a)

Each ingredient carries a non-measured residual interval `r ∈ [r.lo, r.hi]` (ash, carbohydrate,
carriers). A realized lot then satisfies `1 - r.hi ≤ fat + moisture + protein + salt ≤ 1 - r.lo`
inside its COA box. Phase 4 is the case `r = [0, 1]`. Bounds come from `SlabCore.slabUpper` /
`slabLower`, which are sound for every coefficient vector. Additive: no v1 or Phase 4 module
changes.
-/

namespace RobustFormulation

/-! ## Slab ingredient boxes -/

structure SlabIngredientBox where
  ing : IngredientBox
  residual : Interval
  deriving Repr, DecidableEq

/-- Composition as a 4-vector (fat, moisture, protein, salt). -/
def compVec (c : Comp) : Nat → Rat
  | 0 => c.fat
  | 1 => c.moisture
  | 2 => c.protein
  | 3 => c.salt
  | _ => 0

def LinCoeff.toVec (k : LinCoeff) : Nat → Rat
  | 0 => k.f
  | 1 => k.w
  | 2 => k.p
  | 3 => k.s
  | _ => 0

def boxLoVec (ing : IngredientBox) : Nat → Rat
  | 0 => ing.fat.lo
  | 1 => ing.moisture.lo
  | 2 => ing.protein.lo
  | 3 => ing.salt.lo
  | _ => 0

def boxHiVec (ing : IngredientBox) : Nat → Rat
  | 0 => ing.fat.hi
  | 1 => ing.moisture.hi
  | 2 => ing.protein.hi
  | 3 => ing.salt.hi
  | _ => 0

/-- The `SlabCore` slab of an ingredient: COA box and `1 - r.hi ≤ ∑ ≤ 1 - r.lo`. -/
def SlabIngredientBox.toSlabBox (s : SlabIngredientBox) : SlabBox 4 :=
  ⟨boxLoVec s.ing, boxHiVec s.ing, 1 - s.residual.hi, 1 - s.residual.lo⟩

theorem vsum_four (f : Nat → Rat) : vsum 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp only [vsum]; grind

theorem LinCoeff.eval_eq_vsum (k : LinCoeff) (c : Comp) :
    k.eval c = vsum 4 (fun i => k.toVec i * compVec c i) := by
  rw [vsum_four]; simp only [LinCoeff.eval, LinCoeff.toVec, compVec]

/-- A composition inside the COA box whose measured mass closes against the residual. -/
def Comp.InSlabBox (c : Comp) (s : SlabIngredientBox) : Prop :=
  c.InBox s.ing ∧ 1 - s.residual.hi ≤ c.fat + c.moisture + c.protein + c.salt ∧
    c.fat + c.moisture + c.protein + c.salt ≤ 1 - s.residual.lo

theorem Comp.inSlab_of {c : Comp} {s : SlabIngredientBox} (h : c.InSlabBox s) :
    s.toSlabBox.InSlab (compVec c) := by
  obtain ⟨⟨⟨f1, f2⟩, ⟨w1, w2⟩, ⟨p1, p2⟩, ⟨s1, s2⟩⟩, hl, hh⟩ := h
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · match i, hi with
    | 0, _ => exact ⟨f1, f2⟩
    | 1, _ => exact ⟨w1, w2⟩
    | 2, _ => exact ⟨p1, p2⟩
    | 3, _ => exact ⟨s1, s2⟩
    | n + 4, h => exact absurd h (by omega)
  · rw [vsum_four]; exact hl
  · rw [vsum_four]; exact hh

def LinCoeff.slabUpper (k : LinCoeff) (s : SlabIngredientBox) : Rat :=
  RobustFormulation.slabUpper 4 k.toVec s.toSlabBox

def LinCoeff.slabLower (k : LinCoeff) (s : SlabIngredientBox) : Rat :=
  RobustFormulation.slabLower 4 k.toVec s.toSlabBox

theorem LinCoeff.eval_le_slabUpper (k : LinCoeff) {c : Comp} {s : SlabIngredientBox}
    (h : c.InSlabBox s) : k.eval c ≤ k.slabUpper s := by
  rw [k.eval_eq_vsum]; exact RobustFormulation.eval_le_slabUpper _ (Comp.inSlab_of h)

theorem LinCoeff.slabLower_le_eval (k : LinCoeff) {c : Comp} {s : SlabIngredientBox}
    (h : c.InSlabBox s) : k.slabLower s ≤ k.eval c := by
  rw [k.eval_eq_vsum]; exact RobustFormulation.slabLower_le_eval _ (Comp.inSlab_of h)

/-! ## Slab blends and realizations -/

abbrev SlabBlend := List (SlabIngredientBox × Rat)

def SlabBlend.toBlend (sb : SlabBlend) : Blend := sb.map fun l => (l.1.ing, l.2)

def RealizesSlab : SlabBlend → List Comp → Prop
  | [], [] => True
  | l :: ls, c :: cs => c.InSlabBox l.1 ∧ RealizesSlab ls cs
  | _, _ => False

theorem RealizesSlab.realizes :
    ∀ {sb : SlabBlend} {r : List Comp}, RealizesSlab sb r → Realizes sb.toBlend r
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [RealizesSlab] at h
  | _ :: _, [], h => by simp [RealizesSlab] at h
  | _ :: _, _ :: _, h => ⟨h.1.1, RealizesSlab.realizes h.2⟩

def slabUpperSum (κ : IngredientBox → LinCoeff) : SlabBlend → Rat
  | [] => 0
  | (s, x) :: ls => x * (κ s.ing).slabUpper s + slabUpperSum κ ls

def slabLowerSum (κ : IngredientBox → LinCoeff) : SlabBlend → Rat
  | [] => 0
  | (s, x) :: ls => x * (κ s.ing).slabLower s + slabLowerSum κ ls

theorem weightsNonneg_cons {s : SlabIngredientBox} {x : Rat} {ls : SlabBlend}
    (hw : WeightsNonneg (SlabBlend.toBlend ((s, x) :: ls))) :
    0 ≤ x ∧ WeightsNonneg (SlabBlend.toBlend ls) :=
  ⟨hw (s.ing, x) (by simp [SlabBlend.toBlend]),
   fun l hl => hw l (by simp only [SlabBlend.toBlend, List.map_cons, List.mem_cons] at hl ⊢; exact Or.inr hl)⟩

theorem realSum_le_slabUpperSum (κ : IngredientBox → LinCoeff) :
    ∀ (sb : SlabBlend) (r : List Comp), WeightsNonneg sb.toBlend → RealizesSlab sb r →
      realSum κ sb.toBlend r ≤ slabUpperSum κ sb
  | [], [], _, _ => by simp only [SlabBlend.toBlend, List.map, realSum, slabUpperSum]; grind
  | [], _ :: _, _, hr => by simp [RealizesSlab] at hr
  | _ :: _, [], _, hr => by simp [RealizesSlab] at hr
  | (s, x) :: ls, c :: cs, hw, hr => by
      obtain ⟨hx, hls⟩ := weightsNonneg_cons hw
      have ih := realSum_le_slabUpperSum κ ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left ((κ s.ing).eval_le_slabUpper hr.1) hx
      simp only [SlabBlend.toBlend, List.map_cons, realSum, slabUpperSum] at ih ⊢
      grind

theorem slabLowerSum_le_realSum (κ : IngredientBox → LinCoeff) :
    ∀ (sb : SlabBlend) (r : List Comp), WeightsNonneg sb.toBlend → RealizesSlab sb r →
      slabLowerSum κ sb ≤ realSum κ sb.toBlend r
  | [], [], _, _ => by simp only [SlabBlend.toBlend, List.map, realSum, slabLowerSum]; grind
  | [], _ :: _, _, hr => by simp [RealizesSlab] at hr
  | _ :: _, [], _, hr => by simp [RealizesSlab] at hr
  | (s, x) :: ls, c :: cs, hw, hr => by
      obtain ⟨hx, hls⟩ := weightsNonneg_cons hw
      have ih := slabLowerSum_le_realSum κ ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left ((κ s.ing).slabLower_le_eval hr.1) hx
      simp only [SlabBlend.toBlend, List.map_cons, realSum, slabLowerSum] at ih ⊢
      grind

/-! ## Compliance and endpoints -/

/-- Every `Compliant` conjunct except the seasoning-target equality (shared by the exact-target
    statement `Compliant` and the realized-band statement `CompliantWithSeasBand`). -/
def CompliantExceptSeasoning (lim : FSISLimits) (b : Blend) (r : List Comp) (Y : Rat) : Prop :=
  let F := realSum fatK b r
  let W := realSum moistureK b r
  let P := realSum proteinK b r
  let P2 := realSum group2ProteinK b r
  let S := realSum saltK b r
  WeightsNonneg b ∧ weightSum b = 1 ∧
  lim.minSkeletalMeat ≤ roleSum .skeletalMeat b ∧
  roleSum .poultryMeat b ≤ lim.maxPoultryExclWater * (1 - roleSum .waterIce b) ∧
  roleSum .binderSPI b / Y ≤ lim.maxFinishedSPI ∧
  F / Y ≤ lim.maxFat ∧
  F / Y + addedWater318 W P P2 Y lim.group2Allowance ≤ lim.maxFatPlusAddedWater ∧
  lim.minProtein ≤ P / Y ∧
  lim.minSalt ≤ S / Y ∧ S / Y ≤ lim.maxSalt ∧
  1 - Y ≤ W

theorem compliant_iff (lim : FSISLimits) (b : Blend) (r : List Comp) (Y : Rat) :
    Compliant lim b r Y ↔
      CompliantExceptSeasoning lim b r Y ∧ roleSum .seasoning b = lim.seasoningTarget := by
  simp only [Compliant, CompliantExceptSeasoning]
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    exact ⟨⟨a1, a2, a3, a4, a6, a7, a8, a9, a10, a11, a12⟩, a5⟩
  · rintro ⟨⟨a1, a2, a3, a4, a6, a7, a8, a9, a10, a11, a12⟩, a5⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

/-- Compliance for every residual-slab realization and every yield in the interval. -/
def SlabCompliant (lim : FSISLimits) (sb : SlabBlend) : Prop :=
  ∀ (r : List Comp) (Y : Rat), RealizesSlab sb r → inInterval Y lim.cookYield →
    Compliant lim sb.toBlend r Y

/-- Endpoint conditions for every row except the seasoning target. -/
structure SlabCoreEndpoints (lim : FSISLimits) (sb : SlabBlend) : Prop where
  yieldPos : 0 < lim.cookYield.lo
  yieldLeHi : lim.cookYield.lo ≤ lim.cookYield.hi
  yieldHiLeOne : lim.cookYield.hi ≤ 1
  weightsNonneg : WeightsNonneg sb.toBlend
  weightSumOne : weightSum sb.toBlend = 1
  meat : lim.minSkeletalMeat ≤ roleSum .skeletalMeat sb.toBlend
  poultry : roleSum .poultryMeat sb.toBlend ≤
    lim.maxPoultryExclWater * (1 - roleSum .waterIce sb.toBlend)
  spi : AffineUpper (roleSum .binderSPI sb.toBlend) 0 lim.maxFinishedSPI lim.cookYield
  fat : AffineUpper (slabUpperSum fatK sb) 0 lim.maxFat lim.cookYield
  branch1 : AffineUpper (slabUpperSum branch1K sb) 1 (lim.maxFatPlusAddedWater - 1) lim.cookYield
  branch2 : AffineUpper (slabUpperSum branch2K sb) 1
    (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) lim.cookYield
  protein : AffineLower (slabLowerSum proteinK sb) 0 lim.minProtein lim.cookYield
  saltLo : AffineLower (slabLowerSum saltK sb) 0 lim.minSalt lim.cookYield
  saltHi : AffineUpper (slabUpperSum saltK sb) 0 lim.maxSalt lim.cookYield
  shrink : AffineLower (slabLowerSum moistureK sb) 1 (-1) lim.cookYield

structure SlabEndpoints (lim : FSISLimits) (sb : SlabBlend) : Prop
    extends SlabCoreEndpoints lim sb where
  seasoning : roleSum .seasoning sb.toBlend = lim.seasoningTarget

/-- Core of `slabRobust`: every non-seasoning conjunct, for every slab realization and yield. -/
theorem slabCoreRobust {lim : FSISLimits} {sb : SlabBlend} (hE : SlabCoreEndpoints lim sb) :
    ∀ (r : List Comp) (Y : Rat), RealizesSlab sb r → inInterval Y lim.cookYield →
      CompliantExceptSeasoning lim sb.toBlend r Y := by
  intro r Y hrs hY
  have hr := hrs.realizes
  have hYpos : 0 < Y := by have := hE.yieldPos; have := hY.1; grind
  have hw := hE.weightsNonneg
  have hF := realSum_le_slabUpperSum fatK sb r hw hrs
  have hB1 := realSum_le_slabUpperSum branch1K sb r hw hrs
  have hB2 := realSum_le_slabUpperSum branch2K sb r hw hrs
  have hP := slabLowerSum_le_realSum proteinK sb r hw hrs
  have hSlo := slabLowerSum_le_realSum saltK sb r hw hrs
  have hShi := realSum_le_slabUpperSum saltK sb r hw hrs
  have hWlo := slabLowerSum_le_realSum moistureK sb r hw hrs
  have eW := hE.shrink.at hY
  have eSPI := hE.spi.at hY
  have eF := hE.fat.at hY
  have eB1 := hE.branch1.at hY
  have eB2 := hE.branch2.at hY
  have eP := hE.protein.at hY
  have eSlo := hE.saltLo.at hY
  have eShi := hE.saltHi.at hY
  have lin1 := realSum_branch1 sb.toBlend r
  have lin2 := realSum_branch2 sb.toBlend r
  have hsplit := realSum_protein_split sb.toBlend r
  simp only [CompliantExceptSeasoning, addedWater318]
  generalize realSum fatK sb.toBlend r = F at *
  generalize realSum moistureK sb.toBlend r = W at *
  generalize realSum proteinK sb.toBlend r = P at *
  generalize realSum group2ProteinK sb.toBlend r = P2 at *
  generalize realSum nonGroup2ProteinK sb.toBlend r = P1 at *
  generalize realSum saltK sb.toBlend r = S at *
  generalize realSum branch1K sb.toBlend r = B1 at *
  generalize realSum branch2K sb.toBlend r = B2 at *
  refine ⟨hw, hE.weightSumOne, hE.meat, hE.poultry, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

/-- **SlabRobust** (SPEC.md §8.2): the slab endpoint conditions imply finished-product
    compliance for every residual-slab realization and every yield in `[Y_lo, Y_hi]`. -/
theorem slabRobust {lim : FSISLimits} {sb : SlabBlend} (hE : SlabEndpoints lim sb) :
    SlabCompliant lim sb := by
  intro r Y hr hY
  exact (compliant_iff _ _ _ _).2 ⟨slabCoreRobust hE.toSlabCoreEndpoints r Y hr hY, hE.seasoning⟩

/-! ## Input validity and non-emptiness -/

/-- Phase 4 line validity, residual in `[0, 1]`, and a valid (hence non-empty) slab. -/
def checkSlabLineValid (l : SlabIngredientBox × Rat) : Bool :=
  checkCoupledLineValid (l.1.ing, l.2) && checkUnitInterval l.1.residual &&
    checkSlabBoxValid l.1.toSlabBox

def checkSlabDuplicatesConsistent (sb : SlabBlend) : Bool :=
  checkDuplicatesConsistent sb.toBlend &&
    sb.all fun l1 => sb.all fun l2 => l1.1.ing.name != l2.1.ing.name || decide (l1.1.residual = l2.1.residual)

def checkSlabBlendValid (lim : FSISLimits) (sb : SlabBlend) : Bool :=
  checkYieldGuard lim.cookYield && checkLimitsValid lim && sb.all checkSlabLineValid &&
  checkSlabDuplicatesConsistent sb && decide (weightSum sb.toBlend = 1)

theorem checkSlabBlendValid_yieldGuard {lim : FSISLimits} {sb : SlabBlend}
    (h : checkSlabBlendValid lim sb = true) :
    0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1 := by
  simp only [checkSlabBlendValid, Bool.and_eq_true] at h
  exact checkYieldGuard_sound _ h.1.1.1.1

theorem checkSlabBlendValid_weights {lim : FSISLimits} {sb : SlabBlend}
    (h : checkSlabBlendValid lim sb = true) : WeightsNonneg sb.toBlend ∧ weightSum sb.toBlend = 1 := by
  simp only [checkSlabBlendValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun l hl => ?_, h.2⟩
  simp only [SlabBlend.toBlend, List.mem_map] at hl
  obtain ⟨l', hl', rfl⟩ := hl
  have := h.1.1.2 l' hl'
  simp only [checkSlabLineValid, checkCoupledLineValid, checkLineValid, Bool.and_eq_true,
    decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1.1.1

/-- A composition from a 4-vector. -/
def compOfVec (v : Nat → Rat) : Comp := ⟨v 0, v 1, v 2, v 3⟩

theorem inSlabBox_of_inSlab {s : SlabIngredientBox} {v : Nat → Rat} (h : s.toSlabBox.InSlab v) :
    (compOfVec v).InSlabBox s := by
  obtain ⟨hb, hl, hh⟩ := h
  rw [vsum_four] at hl hh
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  exact ⟨⟨h0, h1, h2, h3⟩, hl, hh⟩

/-- **Non-vacuity:** every line of a valid slab blend has a realizable composition. -/
theorem checkSlabBlendValid_nonempty {lim : FSISLimits} {sb : SlabBlend}
    (h : checkSlabBlendValid lim sb = true) : ∀ l ∈ sb, ∃ c : Comp, c.InSlabBox l.1 := by
  simp only [checkSlabBlendValid, Bool.and_eq_true, List.all_eq_true] at h
  intro l hl
  have hv := h.1.1.2 l hl
  simp only [checkSlabLineValid, Bool.and_eq_true] at hv
  obtain ⟨v, hvs⟩ := exists_inSlab (checkSlabBoxValid_sound hv.2)
  exact ⟨compOfVec v, inSlabBox_of_inSlab hvs⟩

/-! ## Checker and verdict -/

def checkSlabRobust (lim : FSISLimits) (sb : SlabBlend) : Bool :=
  let Y := lim.cookYield
  let b := sb.toBlend
  checkSlabBlendValid lim sb &&
  decide (lim.minSkeletalMeat ≤ roleSum .skeletalMeat b) &&
  decide (roleSum .poultryMeat b ≤ lim.maxPoultryExclWater * (1 - roleSum .waterIce b)) &&
  decide (roleSum .seasoning b = lim.seasoningTarget) &&
  affineUpperB (roleSum .binderSPI b) 0 lim.maxFinishedSPI Y &&
  affineUpperB (slabUpperSum fatK sb) 0 lim.maxFat Y &&
  affineUpperB (slabUpperSum branch1K sb) 1 (lim.maxFatPlusAddedWater - 1) Y &&
  affineUpperB (slabUpperSum branch2K sb) 1
    (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) Y &&
  affineLowerB (slabLowerSum proteinK sb) 0 lim.minProtein Y &&
  affineLowerB (slabLowerSum saltK sb) 0 lim.minSalt Y &&
  affineUpperB (slabUpperSum saltK sb) 0 lim.maxSalt Y &&
  affineLowerB (slabLowerSum moistureK sb) 1 (-1) Y

theorem checkSlabRobust_endpoints {lim : FSISLimits} {sb : SlabBlend}
    (h : checkSlabRobust lim sb = true) : SlabEndpoints lim sb := by
  simp only [checkSlabRobust, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hmeat⟩, hpoul⟩, hseas⟩, hspi⟩, hfat⟩, hb1⟩, hb2⟩, hp⟩, hslo⟩, hshi⟩,
    hshr⟩ := h
  have hw := checkSlabBlendValid_weights hv
  have hg := checkSlabBlendValid_yieldGuard hv
  exact
    { yieldPos := hg.1, yieldLeHi := hg.2.1, yieldHiLeOne := hg.2.2, weightsNonneg := hw.1,
      weightSumOne := hw.2, meat := hmeat, poultry := hpoul, seasoning := hseas,
      spi := affineUpperB_sound hspi, fat := affineUpperB_sound hfat,
      branch1 := affineUpperB_sound hb1, branch2 := affineUpperB_sound hb2,
      protein := affineLowerB_sound hp, saltLo := affineLowerB_sound hslo,
      saltHi := affineUpperB_sound hshi, shrink := affineLowerB_sound hshr }

theorem checkSlabRobust_sound {lim : FSISLimits} {sb : SlabBlend}
    (h : checkSlabRobust lim sb = true) : SlabCompliant lim sb :=
  slabRobust (checkSlabRobust_endpoints h)

def evaluateSlab (lim : FSISLimits) (sb : SlabBlend) : Verdict :=
  if checkSlabBlendValid lim sb = false then .invalid
  else if checkSlabRobust lim sb = true then .verified
  else .indeterminate

theorem evaluateSlab_verified_sound {lim : FSISLimits} {sb : SlabBlend}
    (h : evaluateSlab lim sb = .verified) : SlabCompliant lim sb := by
  apply checkSlabRobust_sound
  unfold evaluateSlab at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateSlab_invalid_iff {lim : FSISLimits} {sb : SlabBlend} :
    evaluateSlab lim sb = .invalid ↔ checkSlabBlendValid lim sb = false := by
  unfold evaluateSlab
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> cases h
  · intro h
    simp [h]

theorem evaluateSlab_ne_infeasible (lim : FSISLimits) (sb : SlabBlend) :
    evaluateSlab lim sb ≠ .infeasible := by
  unfold evaluateSlab
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

/-- Slab check bound to the frozen `defaultFSISLimits`. -/
def checkFrozenSlabBenchmark (sb : SlabBlend) : Bool := checkSlabRobust defaultFSISLimits sb

/-- Slab verdict bound to the frozen `defaultFSISLimits`. -/
def evaluateFrozenSlabBenchmark (sb : SlabBlend) : Verdict := evaluateSlab defaultFSISLimits sb

theorem checkFrozenSlabBenchmark_sound (sb : SlabBlend) :
    checkFrozenSlabBenchmark sb = true → SlabCompliant defaultFSISLimits sb :=
  fun h => checkSlabRobust_sound h

theorem evaluateFrozenSlabBenchmark_verified_sound (sb : SlabBlend) :
    evaluateFrozenSlabBenchmark sb = .verified → SlabCompliant defaultFSISLimits sb :=
  fun h => evaluateSlab_verified_sound h

/-! ## Linear sums over slab blends -/

def slabBlendOf : List SlabIngredientBox → Vec → SlabBlend
  | [], _ => []
  | s :: ss, x => (s, x 0) :: slabBlendOf ss (fun j => x (j + 1))

theorem toBlend_slabBlendOf :
    ∀ (ings : List SlabIngredientBox) (x : Vec),
      (slabBlendOf ings x).toBlend = blendOf (ings.map (·.ing)) x
  | [], _ => rfl
  | s :: ss, x => by
      simp only [slabBlendOf, SlabBlend.toBlend, List.map_cons, blendOf] at *
      rw [← toBlend_slabBlendOf ss]; rfl

def sLinSum (g : SlabIngredientBox → Rat) : SlabBlend → Rat
  | [] => 0
  | (s, x) :: ls => x * g s + sLinSum g ls

def sRowOf (g : SlabIngredientBox → Rat) : List SlabIngredientBox → Nat → Rat
  | [], _ => 0
  | s :: _, 0 => g s
  | _ :: ss, j + 1 => sRowOf g ss j

theorem sLinSum_add (f g : SlabIngredientBox → Rat) (sb : SlabBlend) :
    sLinSum (fun s => f s + g s) sb = sLinSum f sb + sLinSum g sb := by
  induction sb with
  | nil => simp only [sLinSum]; grind
  | cons l ls ih => obtain ⟨s, x⟩ := l; simp only [sLinSum]; rw [ih]; grind

theorem sLinSum_neg (f : SlabIngredientBox → Rat) (sb : SlabBlend) :
    sLinSum (fun s => -f s) sb = -sLinSum f sb := by
  induction sb with
  | nil => simp only [sLinSum]; grind
  | cons l ls ih => obtain ⟨s, x⟩ := l; simp only [sLinSum]; rw [ih]; grind

theorem sLinSum_smul (k : Rat) (f : SlabIngredientBox → Rat) (sb : SlabBlend) :
    sLinSum (fun s => k * f s) sb = k * sLinSum f sb := by
  induction sb with
  | nil => simp only [sLinSum]; grind
  | cons l ls ih => obtain ⟨s, x⟩ := l; simp only [sLinSum]; rw [ih]; grind

theorem roleSum_toBlend (r : IngredientRole) (sb : SlabBlend) :
    roleSum r sb.toBlend = sLinSum (fun s => roleInd r s.ing) sb := by
  induction sb with
  | nil => rfl
  | cons l ls ih =>
      obtain ⟨s, x⟩ := l
      simp only [SlabBlend.toBlend, List.map_cons, roleSum, sLinSum, roleInd] at ih ⊢
      rw [ih]
      by_cases h : s.ing.role = r <;> simp [h] <;> grind

theorem weightSum_toBlend (sb : SlabBlend) : weightSum sb.toBlend = sLinSum (fun _ => 1) sb := by
  induction sb with
  | nil => rfl
  | cons l ls ih =>
      obtain ⟨s, x⟩ := l
      simp only [SlabBlend.toBlend, List.map_cons, weightSum, sLinSum] at ih ⊢
      rw [ih]; grind

theorem slabUpperSum_eq_sLinSum (κ : IngredientBox → LinCoeff) (sb : SlabBlend) :
    slabUpperSum κ sb = sLinSum (fun s => (κ s.ing).slabUpper s) sb := by
  induction sb with
  | nil => rfl
  | cons l ls ih => obtain ⟨s, x⟩ := l; simp only [slabUpperSum, sLinSum]; rw [ih]

theorem slabLowerSum_eq_sLinSum (κ : IngredientBox → LinCoeff) (sb : SlabBlend) :
    slabLowerSum κ sb = sLinSum (fun s => (κ s.ing).slabLower s) sb := by
  induction sb with
  | nil => rfl
  | cons l ls ih => obtain ⟨s, x⟩ := l; simp only [slabLowerSum, sLinSum]; rw [ih]

theorem sLinSum_slabBlendOf (g : SlabIngredientBox → Rat) :
    ∀ (ings : List SlabIngredientBox) (x : Vec),
      sLinSum g (slabBlendOf ings x) = dot ings.length (sRowOf g ings) x
  | [], _ => rfl
  | s :: ss, x => by
      rw [List.length_cons, dot_cons]
      simp only [slabBlendOf, sLinSum, sRowOf]
      rw [sLinSum_slabBlendOf g ss]
      grind

theorem weightsNonneg_slabBlendOf (ings : List SlabIngredientBox) (x : Vec)
    (hx : ∀ j < ings.length, 0 ≤ x j) : WeightsNonneg (slabBlendOf ings x).toBlend := by
  rw [toBlend_slabBlendOf]
  exact weightsNonneg_blendOf _ x (by simpa using hx)

theorem nonneg_of_weightsNonneg_slabBlendOf (ings : List SlabIngredientBox) (x : Vec)
    (hw : WeightsNonneg (slabBlendOf ings x).toBlend) : ∀ j < ings.length, 0 ≤ x j := by
  rw [toBlend_slabBlendOf] at hw
  have := nonneg_of_weightsNonneg_blendOf _ x hw
  simpa using this

/-! ## Canonical slab LP and bridges -/

/-- Row `i` of the slab LP: `robustRow` with `slabUpper` on rows 8–13, 18–19 and `slabLower`
    on rows 14–17, 20–21. -/
def slabRow (lim : FSISLimits) : Nat → (SlabIngredientBox → Rat) × Rat
  | 0 => (fun _ => 1, 1)
  | 1 => (fun _ => -1, -1)
  | 2 => (fun s => roleInd .skeletalMeat s.ing, lim.minSkeletalMeat)
  | 3 => (fun s => -roleInd .poultryMeat s.ing + -lim.maxPoultryExclWater * roleInd .waterIce s.ing,
          -lim.maxPoultryExclWater)
  | 4 => (fun s => roleInd .seasoning s.ing, lim.seasoningTarget)
  | 5 => (fun s => -roleInd .seasoning s.ing, -lim.seasoningTarget)
  | 6 => (fun s => -roleInd .binderSPI s.ing, -(0 + lim.maxFinishedSPI * lim.cookYield.lo))
  | 7 => (fun s => -roleInd .binderSPI s.ing, -(0 + lim.maxFinishedSPI * lim.cookYield.hi))
  | 8 => (fun s => -(fatK s.ing).slabUpper s, -(0 + lim.maxFat * lim.cookYield.lo))
  | 9 => (fun s => -(fatK s.ing).slabUpper s, -(0 + lim.maxFat * lim.cookYield.hi))
  | 10 => (fun s => -(branch1K s.ing).slabUpper s,
           -(1 + (lim.maxFatPlusAddedWater - 1) * lim.cookYield.lo))
  | 11 => (fun s => -(branch1K s.ing).slabUpper s,
           -(1 + (lim.maxFatPlusAddedWater - 1) * lim.cookYield.hi))
  | 12 => (fun s => -(branch2K s.ing).slabUpper s,
           -(1 + (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) * lim.cookYield.lo))
  | 13 => (fun s => -(branch2K s.ing).slabUpper s,
           -(1 + (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) * lim.cookYield.hi))
  | 14 => (fun s => (proteinK s.ing).slabLower s, 0 + lim.minProtein * lim.cookYield.lo)
  | 15 => (fun s => (proteinK s.ing).slabLower s, 0 + lim.minProtein * lim.cookYield.hi)
  | 16 => (fun s => (saltK s.ing).slabLower s, 0 + lim.minSalt * lim.cookYield.lo)
  | 17 => (fun s => (saltK s.ing).slabLower s, 0 + lim.minSalt * lim.cookYield.hi)
  | 18 => (fun s => -(saltK s.ing).slabUpper s, -(0 + lim.maxSalt * lim.cookYield.lo))
  | 19 => (fun s => -(saltK s.ing).slabUpper s, -(0 + lim.maxSalt * lim.cookYield.hi))
  | 20 => (fun s => (moistureK s.ing).slabLower s, 1 + -1 * lim.cookYield.lo)
  | 21 => (fun s => (moistureK s.ing).slabLower s, 1 + -1 * lim.cookYield.hi)
  | _ => (fun _ => 0, 0)

/-- Rows 0–3 and 6–21: everything but the seasoning target. -/
def SlabCoreRowsHold (lim : FSISLimits) (sb : SlabBlend) : Prop :=
  ∀ i < robustM, i ≠ 4 → i ≠ 5 → (slabRow lim i).2 ≤ sLinSum (slabRow lim i).1 sb

def SlabRowsHold (lim : FSISLimits) (sb : SlabBlend) : Prop :=
  ∀ i < robustM, (slabRow lim i).2 ≤ sLinSum (slabRow lim i).1 sb

theorem slabCoreEndpoints_of_rows {lim : FSISLimits} {sb : SlabBlend}
    (hg : 0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1)
    (hw : WeightsNonneg sb.toBlend) (h : SlabCoreRowsHold lim sb) : SlabCoreEndpoints lim sb := by
  have r0 := h 0 (by decide) (by decide) (by decide)
  have r1 := h 1 (by decide) (by decide) (by decide)
  have r2 := h 2 (by decide) (by decide) (by decide)
  have r3 := h 3 (by decide) (by decide) (by decide)
  have r6 := h 6 (by decide) (by decide) (by decide)
  have r7 := h 7 (by decide) (by decide) (by decide)
  have r8 := h 8 (by decide) (by decide) (by decide)
  have r9 := h 9 (by decide) (by decide) (by decide)
  have r10 := h 10 (by decide) (by decide) (by decide)
  have r11 := h 11 (by decide) (by decide) (by decide)
  have r12 := h 12 (by decide) (by decide) (by decide)
  have r13 := h 13 (by decide) (by decide) (by decide)
  have r14 := h 14 (by decide) (by decide) (by decide)
  have r15 := h 15 (by decide) (by decide) (by decide)
  have r16 := h 16 (by decide) (by decide) (by decide)
  have r17 := h 17 (by decide) (by decide) (by decide)
  have r18 := h 18 (by decide) (by decide) (by decide)
  have r19 := h 19 (by decide) (by decide) (by decide)
  have r20 := h 20 (by decide) (by decide) (by decide)
  have r21 := h 21 (by decide) (by decide) (by decide)
  simp only [slabRow, sLinSum_add, sLinSum_neg, sLinSum_smul] at r0 r1 r2 r3 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21
  refine
    { yieldPos := hg.1, yieldLeHi := hg.2.1, yieldHiLeOne := hg.2.2, weightsNonneg := hw,
      weightSumOne := ?_, meat := ?_, poultry := ?_, spi := ?_, fat := ?_,
      branch1 := ?_, branch2 := ?_, protein := ?_, saltLo := ?_, saltHi := ?_, shrink := ?_ }
  all_goals
    simp only [AffineUpper, AffineLower, roleSum_toBlend, weightSum_toBlend,
      slabUpperSum_eq_sLinSum, slabLowerSum_eq_sLinSum]
    grind

theorem slabEndpoints_of_rows {lim : FSISLimits} {sb : SlabBlend}
    (hg : 0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1)
    (hw : WeightsNonneg sb.toBlend) (h : SlabRowsHold lim sb) : SlabEndpoints lim sb := by
  have core := slabCoreEndpoints_of_rows hg hw (fun i hi _ _ => h i hi)
  have r4 := h 4 (by decide)
  have r5 := h 5 (by decide)
  simp only [slabRow, sLinSum_neg] at r4 r5
  exact { core with seasoning := by rw [roleSum_toBlend]; grind }

theorem slabRows_of_endpoints {lim : FSISLimits} {sb : SlabBlend} (h : SlabEndpoints lim sb) :
    SlabRowsHold lim sb := by
  have e1 := h.weightSumOne; have e2 := h.meat; have e3 := h.poultry; have e4 := h.seasoning
  have e5 := h.spi; have e6 := h.fat; have e7 := h.branch1; have e8 := h.branch2
  have e9 := h.protein; have e10 := h.saltLo; have e11 := h.saltHi; have e12 := h.shrink
  simp only [AffineUpper, AffineLower, roleSum_toBlend, weightSum_toBlend,
    slabUpperSum_eq_sLinSum, slabLowerSum_eq_sLinSum] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ =>
      simp only [slabRow, sLinSum_add, sLinSum_neg, sLinSum_smul]
      grind
  | n + 22, hn => exact absurd hn (by simp only [robustM]; omega)

/-- **Canonical slab robust LP** (22 rows) built from `lim` and the slab ingredient list. -/
def buildSlabRobustLP (lim : FSISLimits) (ings : List SlabIngredientBox) : LPData where
  m := robustM
  n := ings.length
  A := fun i j => sRowOf (slabRow lim i).1 ings j
  b := fun i => (slabRow lim i).2
  c := sRowOf (fun s => s.ing.costPerKg) ings

def slabLpCost (ings : List SlabIngredientBox) (x : Vec) : Rat :=
  dot ings.length (sRowOf (fun s => s.ing.costPerKg) ings) x

theorem mulVec_buildSlabRobustLP (lim : FSISLimits) (ings : List SlabIngredientBox) (x : Vec)
    (i : Nat) :
    mulVec (buildSlabRobustLP lim ings).A (buildSlabRobustLP lim ings).n x i =
      sLinSum (slabRow lim i).1 (slabBlendOf ings x) := by
  rw [sLinSum_slabBlendOf]; rfl

theorem slabRobustLP_feasible_endpoints {lim : FSISLimits} {ings : List SlabIngredientBox}
    {x : Vec}
    (hg : 0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1)
    (hx : ∀ j < (buildSlabRobustLP lim ings).n, 0 ≤ x j)
    (hAx : ∀ i < (buildSlabRobustLP lim ings).m,
      (buildSlabRobustLP lim ings).b i ≤
        mulVec (buildSlabRobustLP lim ings).A (buildSlabRobustLP lim ings).n x i) :
    SlabEndpoints lim (slabBlendOf ings x) := by
  apply slabEndpoints_of_rows hg (weightsNonneg_slabBlendOf ings x hx)
  intro i hi
  have := hAx i hi
  rw [mulVec_buildSlabRobustLP] at this
  exact this

theorem slabRobustLP_of_endpoints {lim : FSISLimits} {ings : List SlabIngredientBox} {x : Vec}
    (h : SlabEndpoints lim (slabBlendOf ings x)) :
    (∀ j < (buildSlabRobustLP lim ings).n, 0 ≤ x j) ∧
    ∀ i < (buildSlabRobustLP lim ings).m,
      (buildSlabRobustLP lim ings).b i ≤
        mulVec (buildSlabRobustLP lim ings).A (buildSlabRobustLP lim ings).n x i := by
  refine ⟨nonneg_of_weightsNonneg_slabBlendOf ings x h.weightsNonneg, fun i hi => ?_⟩
  rw [mulVec_buildSlabRobustLP]
  exact slabRows_of_endpoints h i hi

theorem slabRobustLP_farkas_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {cert : FarkasCert}
    (h : checkFarkasIneq (buildSlabRobustLP lim ings).m (buildSlabRobustLP lim ings).n
      (buildSlabRobustLP lim ings).A (buildSlabRobustLP lim ings).b cert = true) :
    ∀ x : Vec, ¬ SlabEndpoints lim (slabBlendOf ings x) := by
  intro x hE
  exact checkFarkasIneq_sound h ⟨x, slabRobustLP_of_endpoints hE⟩

def checkSlabRobustOptimal (lim : FSISLimits) (ings : List SlabIngredientBox)
    (cert : PrimalDualCert) : Bool :=
  let lp := buildSlabRobustLP lim ings
  checkSlabBlendValid lim (slabBlendOf ings (Vec.ofList cert.primal)) &&
    checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkSlabRobustOptimal_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {cert : PrimalDualCert} (h : checkSlabRobustOptimal lim ings cert = true) :
    SlabEndpoints lim (slabBlendOf ings (Vec.ofList cert.primal)) ∧
    cert.primalObj = slabLpCost ings (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, SlabEndpoints lim (slabBlendOf ings x') →
      slabLpCost ings (Vec.ofList cert.primal) ≤ slabLpCost ings x' + cert.epsilon := by
  simp only [checkSlabRobustOptimal, Bool.and_eq_true] at h
  have hg := checkSlabBlendValid_yieldGuard h.1
  have hs := checkPrimalDual_sound h.2
  refine ⟨slabRobustLP_feasible_endpoints hg hs.1 hs.2.1, checkPrimalDual_primalObj h.2, ?_⟩
  intro x' hE'
  have hf := slabRobustLP_of_endpoints hE'
  exact hs.2.2 x' hf.1 hf.2

/-! ## Verdict with Farkas (length-guarded from day 1) -/

def evaluateSlabWithFarkas (lim : FSISLimits) (ings : List SlabIngredientBox) (xs : List Rat)
    (ray : FarkasCert) : Verdict :=
  if xs.length != ings.length then .invalid
  else
    match evaluateSlab lim (slabBlendOf ings (Vec.ofList xs)) with
    | .indeterminate =>
        if checkFarkasIneq (buildSlabRobustLP lim ings).m (buildSlabRobustLP lim ings).n
            (buildSlabRobustLP lim ings).A (buildSlabRobustLP lim ings).b ray then .infeasible
        else .indeterminate
    | v => v

theorem evaluateSlabWithFarkas_length_mismatch
    (lim : FSISLimits) (ings : List SlabIngredientBox) (xs : List Rat) (ray : FarkasCert)
    (hlen : xs.length ≠ ings.length) :
    evaluateSlabWithFarkas lim ings xs ray = .invalid := by
  unfold evaluateSlabWithFarkas
  simp [hlen]

theorem evaluateSlabWithFarkas_length {lim : FSISLimits} {ings : List SlabIngredientBox}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateSlabWithFarkas lim ings xs ray ≠ .invalid) :
    xs.length = ings.length := by
  by_cases hl : xs.length = ings.length
  · exact hl
  · exact absurd (evaluateSlabWithFarkas_length_mismatch lim ings xs ray hl) h

theorem evaluateSlab_infeasible_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {xs : List Rat} {ray : FarkasCert}
    (h : evaluateSlabWithFarkas lim ings xs ray = .infeasible) :
    (∀ x : Vec, ¬ SlabEndpoints lim (slabBlendOf ings x)) ∧
    ∀ x : Vec, checkSlabRobust lim (slabBlendOf ings x) = false := by
  have hF : checkFarkasIneq (buildSlabRobustLP lim ings).m (buildSlabRobustLP lim ings).n
      (buildSlabRobustLP lim ings).A (buildSlabRobustLP lim ings).b ray = true := by
    unfold evaluateSlabWithFarkas at h
    split at h
    · cases h
    · split at h
      · split at h
        · assumption
        · cases h
      · exact absurd h (evaluateSlab_ne_infeasible lim _)
  have hno := slabRobustLP_farkas_sound hF
  refine ⟨hno, fun x => ?_⟩
  cases hc : checkSlabRobust lim (slabBlendOf ings x) with
  | false => rfl
  | true => exact absurd (checkSlabRobust_endpoints hc) (hno x)

theorem evaluateSlabWithFarkas_verified_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateSlabWithFarkas lim ings xs ray = .verified) :
    SlabCompliant lim (slabBlendOf ings (Vec.ofList xs)) := by
  apply evaluateSlab_verified_sound
  unfold evaluateSlabWithFarkas at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · assumption

/-! ## Slab Price of Robustness -/

def nominalSlabBox (s : SlabIngredientBox) (c : Comp) : SlabIngredientBox :=
  { s with ing := nominalBox s.ing c }

def nominalSlabIngs (ings : List SlabIngredientBox) (noms : List Comp) : List SlabIngredientBox :=
  List.zipWith nominalSlabBox ings noms

/-- Every nominal composition is in its COA box and closes against its residual interval. -/
def checkNominalSlabInBox : List SlabIngredientBox → List Comp → Bool
  | [], [] => true
  | s :: ss, c :: cs =>
      checkInBox c s.ing &&
      decide (1 - s.residual.hi ≤ c.fat + c.moisture + c.protein + c.salt) &&
      decide (c.fat + c.moisture + c.protein + c.salt ≤ 1 - s.residual.lo) &&
      checkNominalSlabInBox ss cs
  | _, _ => false

theorem checkNominalSlabInBox_realizes :
    ∀ {ings : List SlabIngredientBox} {noms : List Comp}, checkNominalSlabInBox ings noms = true →
      ∀ x : Vec, RealizesSlab (slabBlendOf ings x) noms
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp [checkNominalSlabInBox] at h
  | _ :: _, [], h, _ => by simp [checkNominalSlabInBox] at h
  | s :: ss, c :: cs, h, x => by
      simp only [checkNominalSlabInBox, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨⟨checkInBox_sound h.1.1.1, h.1.1.2, h.1.2⟩,
        checkNominalSlabInBox_realizes h.2 (fun j => x (j + 1))⟩

def checkSlabPriceOfRobustness (lim : FSISLimits) (ings : List SlabIngredientBox)
    (noms : List Comp) (yNom : Rat) (rob nom : PrimalDualCert) : Bool :=
  checkNominalSlabInBox ings noms &&
  decide (lim.cookYield.lo ≤ yNom) && decide (yNom ≤ lim.cookYield.hi) &&
  decide (rob.epsilon = 0) && decide (nom.epsilon = 0) &&
  checkSlabRobustOptimal lim ings rob &&
  checkSlabRobustOptimal (nominalLimits lim yNom) (nominalSlabIngs ings noms) nom

theorem checkSlabPriceOfRobustness_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {noms : List Comp} {yNom : Rat} {rob nom : PrimalDualCert}
    (h : checkSlabPriceOfRobustness lim ings noms yNom rob nom = true) :
    (∀ x : Vec, RealizesSlab (slabBlendOf ings x) noms) ∧ inInterval yNom lim.cookYield ∧
    rob.epsilon = 0 ∧ nom.epsilon = 0 ∧
    SlabEndpoints lim (slabBlendOf ings (Vec.ofList rob.primal)) ∧
    rob.primalObj = slabLpCost ings (Vec.ofList rob.primal) ∧
    (∀ x' : Vec, SlabEndpoints lim (slabBlendOf ings x') →
      slabLpCost ings (Vec.ofList rob.primal) ≤ slabLpCost ings x') ∧
    SlabEndpoints (nominalLimits lim yNom)
      (slabBlendOf (nominalSlabIngs ings noms) (Vec.ofList nom.primal)) ∧
    nom.primalObj = slabLpCost (nominalSlabIngs ings noms) (Vec.ofList nom.primal) ∧
    (∀ x' : Vec,
      SlabEndpoints (nominalLimits lim yNom) (slabBlendOf (nominalSlabIngs ings noms) x') →
        slabLpCost (nominalSlabIngs ings noms) (Vec.ofList nom.primal) ≤
          slabLpCost (nominalSlabIngs ings noms) x') := by
  simp only [checkSlabPriceOfRobustness, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hbox, hlo⟩, hhi⟩, her⟩, hen⟩, hr⟩, hn⟩ := h
  have sr := checkSlabRobustOptimal_sound hr
  have sn := checkSlabRobustOptimal_sound hn
  refine ⟨checkNominalSlabInBox_realizes hbox, ⟨hlo, hhi⟩, her, hen, sr.1, sr.2.1, ?_, sn.1,
    sn.2.1, ?_⟩
  · intro x' hx'; have := sr.2.2 x' hx'; rw [her] at this; grind
  · intro x' hx'; have := sn.2.2 x' hx'; rw [hen] at this; grind

end RobustFormulation
