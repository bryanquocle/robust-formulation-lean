import RobustFormulation.ResidualSlab

/-!
# Operational margins, weighing robustness and plant batches (SPEC.md §8.3, Phase 5b)

* `MarginSpec` / `tightenLimits`: additive guardbands on the modeled baseline limits and a
  widened yield interval; `tightenLimits_monotone` proves guardbanded compliance implies
  compliance under the original limits. For `defaultFSISLimits` the baseline is the encoded
  9 CFR 319.180 / 318.22 / 424.21 limits plus house specifications, under moisture-only cook
  shrink and the SPEC.md §5/§8 exclusions; it is not a full statement of regulatory
  compliance.
* `checkMarginsValid` / `evaluateGuardbandedPlantBatch`: checked guardband entry point whose
  `.verified` verdict lifts back to the baseline limits (P5-07).
* `checkDesignatedPlantSheet` / `evaluateDesignatedPlantSheet`: the 100 kg, 0.1 kg grid,
  50 g / 10 g benchmark sheet contract (P5-02).
* `ScaleSpec`: batch mass, per-ingredient fractional weighing tolerances `τ j` and a realized
  seasoning band around the fixed seasoning target.
* `buildScaleSlabLP`: the 24-row LP. Rows 0–1 (`∑ x = 1`) and 4–5 (seasoning target) are
  unshifted; rows 2–3, 6–21 and the realized seasoning band rows 22–23 are shifted by
  `∑ |a j - rhs| τ j` (`SlabCore.symMassBox_ratio_ge`). `scaleSlabLP_feasible_sound` proves
  compliance for every weighing within tolerance, every slab realization and every yield.
* `checkPlantBatch` / `evaluatePlantBatch`: verify a discretized kg batch sheet directly with
  `SlabCore.massBox_ratio_ge`, with no rounding assumption.
-/

namespace RobustFormulation

/-! ## Operational margins -/

structure MarginSpec where
  fatMargin : Rat
  fawMargin : Rat
  proteinMargin : Rat
  saltLoMargin : Rat
  saltHiMargin : Rat
  yieldLoMargin : Rat
  yieldHiMargin : Rat
  deriving Repr

/-- 0.25 pp on fat, fat + added water and protein; yield widened to `[0.875, 0.925]`. -/
def defaultMargins : MarginSpec :=
  ⟨25/10000, 25/10000, 25/10000, 0, 0, 5/1000, 5/1000⟩

def checkMarginsNonneg (m : MarginSpec) : Bool :=
  decide (0 ≤ m.fatMargin) && decide (0 ≤ m.fawMargin) && decide (0 ≤ m.proteinMargin) &&
  decide (0 ≤ m.saltLoMargin) && decide (0 ≤ m.saltHiMargin) && decide (0 ≤ m.yieldLoMargin) &&
  decide (0 ≤ m.yieldHiMargin)

def tightenLimits (lim : FSISLimits) (m : MarginSpec) : FSISLimits :=
  { lim with
    maxFat := lim.maxFat - m.fatMargin
    maxFatPlusAddedWater := lim.maxFatPlusAddedWater - m.fawMargin
    minProtein := lim.minProtein + m.proteinMargin
    minSalt := lim.minSalt + m.saltLoMargin
    maxSalt := lim.maxSalt - m.saltHiMargin
    cookYield := ⟨lim.cookYield.lo - m.yieldLoMargin, lim.cookYield.hi + m.yieldHiMargin⟩ }

theorem compliantExcept_of_tighten {lim : FSISLimits} {m : MarginSpec}
    (hm : checkMarginsNonneg m = true) {b : Blend} {r : List Comp} {Y : Rat}
    (h : CompliantExceptSeasoning (tightenLimits lim m) b r Y) :
    CompliantExceptSeasoning lim b r Y := by
  simp only [checkMarginsNonneg, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, m5⟩, _⟩, _⟩ := hm
  simp only [CompliantExceptSeasoning, tightenLimits] at h ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  exact ⟨a1, a2, a3, a4, a5, by grind, by grind, by grind, by grind, by grind, a11⟩

theorem inInterval_tighten {lim : FSISLimits} {m : MarginSpec} (hm : checkMarginsNonneg m = true)
    {Y : Rat} (hY : inInterval Y lim.cookYield) : inInterval Y (tightenLimits lim m).cookYield := by
  simp only [checkMarginsNonneg, Bool.and_eq_true, decide_eq_true_eq] at hm
  simp only [inInterval, tightenLimits] at hY ⊢
  grind

/-- **Margin monotonicity:** guardbanded slab compliance implies compliance under the
    modeled baseline limits `lim` (for `defaultFSISLimits`: encoded 9 CFR 319.180 / 318.22 / 424.21 limits plus house specifications, under moisture-only cook shrink and the SPEC.md §5/§8 exclusions). -/
theorem tightenLimits_monotone {lim : FSISLimits} {m : MarginSpec} {sb : SlabBlend}
    (hm : checkMarginsNonneg m = true) (h : SlabCompliant (tightenLimits lim m) sb) :
    SlabCompliant lim sb := by
  intro r Y hr hY
  have := (compliant_iff _ _ _ _).1 (h r Y hr (inInterval_tighten hm hY))
  exact (compliant_iff _ _ _ _).2 ⟨compliantExcept_of_tighten hm this.1, this.2⟩

theorem defaultMargins_nonneg : checkMarginsNonneg defaultMargins = true := by decide +kernel

/-! ## Weighing tolerances and the realized seasoning band -/

structure ScaleSpec where
  batchMassKg : Rat
  taus : List Rat
  seasoningBand : Rat
  deriving Repr

/-- 100 kg batch, ±50 g on the three majors, ±10 g on the three minors, ±0.05% seasoning. -/
def defaultScale : ScaleSpec :=
  ⟨100, [5/10000, 5/10000, 5/10000, 1/10000, 1/10000, 1/10000], 5/10000⟩

/-- `Compliant` with the seasoning-target equality replaced by the realized band
    `[target - band, target + band]` (weighing moves realized seasoning off the target). -/
def CompliantWithSeasBand (lim : FSISLimits) (band : Rat) (b : Blend) (r : List Comp) (Y : Rat) :
    Prop :=
  CompliantExceptSeasoning lim b r Y ∧
    lim.seasoningTarget - band ≤ roleSum .seasoning b ∧
    roleSum .seasoning b ≤ lim.seasoningTarget + band

def SlabBandCompliant (lim : FSISLimits) (band : Rat) (sb : SlabBlend) : Prop :=
  ∀ (r : List Comp) (Y : Rat), RealizesSlab sb r → inInterval Y lim.cookYield →
    CompliantWithSeasBand lim band sb.toBlend r Y

theorem compliantWithSeasBand_of_compliant {lim : FSISLimits} {band : Rat} {b : Blend}
    {r : List Comp} {Y : Rat} (hb : 0 ≤ band) (h : Compliant lim b r Y) :
    CompliantWithSeasBand lim band b r Y := by
  have := (compliant_iff _ _ _ _).1 h
  exact ⟨this.1, by grind, by grind⟩

theorem tightenLimits_monotone_band {lim : FSISLimits} {m : MarginSpec} {band : Rat}
    {sb : SlabBlend} (hm : checkMarginsNonneg m = true)
    (h : SlabBandCompliant (tightenLimits lim m) band sb) : SlabBandCompliant lim band sb := by
  intro r Y hr hY
  obtain ⟨h1, h2, h3⟩ := h r Y hr (inInterval_tighten hm hY)
  exact ⟨compliantExcept_of_tighten hm h1, h2, h3⟩

/-! ## The 24 realized rows -/

/-- Rows 0–21 are `slabRow`; rows 22–23 are the realized seasoning band. -/
def realRow (lim : FSISLimits) (band : Rat) (i : Nat) : (SlabIngredientBox → Rat) × Rat :=
  if i = 22 then (fun s => roleInd .seasoning s.ing, lim.seasoningTarget - band)
  else if i = 23 then (fun s => -roleInd .seasoning s.ing, -(lim.seasoningTarget + band))
  else slabRow lim i

abbrev scaleM : Nat := 24

theorem realRow_lt {lim : FSISLimits} {band : Rat} {i : Nat} (h : i < 22) :
    realRow lim band i = slabRow lim i := by
  unfold realRow; split
  · omega
  · split
    · omega
    · rfl

/-- Rows 0–3 and 6–23 hold (the target rows 4–5 are not required of a realized blend). -/
def BandRowsHold (lim : FSISLimits) (band : Rat) (sb : SlabBlend) : Prop :=
  ∀ i < scaleM, i ≠ 4 → i ≠ 5 → (realRow lim band i).2 ≤ sLinSum (realRow lim band i).1 sb

theorem bandCompliant_of_rows {lim : FSISLimits} {band : Rat} {sb : SlabBlend}
    (hg : 0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1)
    (hw : WeightsNonneg sb.toBlend) (h : BandRowsHold lim band sb) :
    SlabBandCompliant lim band sb := by
  have core : SlabCoreEndpoints lim sb := slabCoreEndpoints_of_rows hg hw (fun i hi h4 h5 => by
    have := h i (by simp only [scaleM, robustM] at hi ⊢; omega) h4 h5
    rwa [realRow_lt (by simp only [robustM] at hi; omega)] at this)
  have r22 := h 22 (by decide) (by decide) (by decide)
  have r23 := h 23 (by decide) (by decide) (by decide)
  simp only [realRow] at r22 r23
  simp at r22 r23
  rw [sLinSum_neg] at r23
  intro r Y hr hY
  refine ⟨slabCoreRobust core r Y hr hY, ?_, ?_⟩ <;> rw [roleSum_toBlend] <;> grind

/-! ## The 24-row scale-robust LP -/

/-- Target rows 0, 1, 4, 5 are not shifted. -/
def isShifted (i : Nat) : Bool := !(i == 0 || i == 1 || i == 4 || i == 5)

/-- Weighing shift of row `i`: `∑_j |a_ij - rhs_i| τ_j`. -/
def scaleShift (lim : FSISLimits) (band : Rat) (ings : List SlabIngredientBox) (taus : List Rat)
    (i : Nat) : Rat :=
  vsum ings.length (fun j =>
    qabs (sRowOf (realRow lim band i).1 ings j - (realRow lim band i).2) * Vec.ofList taus j)

/-- **Canonical 24-row scale-robust slab LP** over target weight fractions `x`. -/
def buildScaleSlabLP (lim : FSISLimits) (ings : List SlabIngredientBox) (taus : List Rat)
    (band : Rat) : LPData where
  m := scaleM
  n := ings.length
  A := fun i j => sRowOf (realRow lim band i).1 ings j
  b := fun i => (realRow lim band i).2 + (if isShifted i then scaleShift lim band ings taus i else 0)
  c := sRowOf (fun s => s.ing.costPerKg) ings

theorem dot_eq_vsum (n : Nat) (u v : Vec) : dot n u v = vsum n (fun j => u j * v j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, vsum]; rw [ih]

theorem sRowOf_const (c : Rat) : ∀ (ings : List SlabIngredientBox) (j : Nat), j < ings.length →
    sRowOf (fun _ => c) ings j = c
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: ss, j + 1, h => sRowOf_const c ss j (by simp at h; omega)

theorem vsum_mul_div (n : Nat) (a μ : Nat → Rat) (S : Rat) :
    vsum n (fun j => a j * (μ j / S)) = vsum n (fun j => a j * μ j) / S := by
  rw [Rat.div_def, ← vsum_const_mul_left]
  exact vsum_congr (fun j _ => by rw [Rat.div_def]; grind)

/-- Realized row value for normalized weighings `m / ∑ m`. -/
theorem sLinSum_normalized (g : SlabIngredientBox → Rat) (ings : List SlabIngredientBox) (m : Vec) :
    sLinSum g (slabBlendOf ings (fun j => m j / vsum ings.length m)) =
      vsum ings.length (fun j => sRowOf g ings j * m j) / vsum ings.length m := by
  rw [sLinSum_slabBlendOf, dot_eq_vsum, vsum_mul_div]

theorem normalized_sum_one (ings : List SlabIngredientBox) (m : Vec) (hS : 0 < vsum ings.length m) :
    vsum ings.length (fun j => sRowOf (fun _ => 1) ings j * m j) / vsum ings.length m = 1 := by
  have e : vsum ings.length (fun j => sRowOf (fun _ => 1) ings j * m j) = vsum ings.length m :=
    vsum_congr (fun j hj => by rw [sRowOf_const 1 ings j hj]; grind)
  rw [e, Rat.div_def, Rat.mul_inv_cancel _ (by grind)]

theorem normalized_sum_neg_one (ings : List SlabIngredientBox) (m : Vec)
    (hS : 0 < vsum ings.length m) :
    vsum ings.length (fun j => sRowOf (fun _ => -1) ings j * m j) / vsum ings.length m = -1 := by
  have e : vsum ings.length (fun j => sRowOf (fun _ => -1) ings j * m j) = -vsum ings.length m := by
    rw [← vsum_neg]; exact vsum_congr (fun j hj => by rw [sRowOf_const (-1) ings j hj]; grind)
  have hc : vsum ings.length m * (vsum ings.length m)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  rw [e, Rat.div_def]; grind

theorem normalized_nonneg (ings : List SlabIngredientBox) (m : Vec) (hS : 0 < vsum ings.length m)
    (hm : ∀ j < ings.length, 0 ≤ m j) :
    WeightsNonneg (slabBlendOf ings (fun j => m j / vsum ings.length m)).toBlend :=
  weightsNonneg_slabBlendOf ings _ (fun j hj => by
    have hinv : 0 ≤ (vsum ings.length m)⁻¹ := by have := Rat.inv_pos.mpr hS; grind
    rw [Rat.div_def]; exact Rat.mul_nonneg (hm j hj) hinv)

/-- Shared step: if every shifted row holds in the realized-ratio form, the realized blend
    meets `BandRowsHold`. -/
theorem bandRows_of_ratios {lim : FSISLimits} {band : Rat} {ings : List SlabIngredientBox}
    {m : Vec} (hS : 0 < vsum ings.length m)
    (h : ∀ i < scaleM, isShifted i = true →
      (realRow lim band i).2 ≤
        vsum ings.length (fun j => sRowOf (realRow lim band i).1 ings j * m j) / vsum ings.length m) :
    BandRowsHold lim band (slabBlendOf ings (fun j => m j / vsum ings.length m)) := by
  intro i hi h4 h5
  rw [sLinSum_normalized]
  by_cases h0 : i = 0
  · subst h0; simp only [realRow, slabRow]; simp; rw [normalized_sum_one ings m hS]; grind
  by_cases h1 : i = 1
  · subst h1; simp only [realRow, slabRow]; simp; rw [normalized_sum_neg_one ings m hS]; grind
  exact h i hi (by simp [isShifted, h0, h1, h4, h5])

/-- **Scale-robust soundness.** A nonnegative target `x` feasible for the 24-row LP stays
    compliant (with realized seasoning in the band) for every weighing `μ` with
    `|μ j - x j| ≤ τ j`, every residual-slab realization and every yield in the interval.

    Weighing domain (P5-03): the box `[x j - τ j, x j + τ j]` is the physical weighing set
    exactly when `x j ≥ τ j` for every `j`. When `0 ≤ x j < τ j` (with `τ j > 0`) the box
    includes negative masses the plant can never weigh, so the shift is conservatively
    sufficient, not exact; set `τ j = 0` for a zero-use ingredient. LP optimality is over the
    shifted 24-row LP, not over the clipped physical box. -/
theorem scaleSlabLP_feasible_sound {lim : FSISLimits} {band : Rat}
    {ings : List SlabIngredientBox} {taus : List Rat} {x : Vec}
    (hg : checkYieldGuard lim.cookYield = true)
    (hτ : vsum ings.length (Vec.ofList taus) < 1)
    (hAx : ∀ i < scaleM, (buildScaleSlabLP lim ings taus band).b i ≤
      mulVec (buildScaleSlabLP lim ings taus band).A ings.length x i) :
    ∀ μ : Vec, (∀ j < ings.length, 0 ≤ μ j ∧ x j - Vec.ofList taus j ≤ μ j ∧
        μ j ≤ x j + Vec.ofList taus j) →
      SlabBandCompliant lim band (slabBlendOf ings (fun j => μ j / vsum ings.length μ)) := by
  intro μ hμ
  have hsum : vsum ings.length x = 1 := by
    have r0 := hAx 0 (by decide)
    have r1 := hAx 1 (by decide)
    simp only [buildScaleSlabLP, mulVec, dot_eq_vsum, realRow, slabRow, isShifted] at r0 r1
    simp at r0 r1
    have e0 : vsum ings.length (fun j => sRowOf (fun _ => 1) ings j * x j) = vsum ings.length x :=
      vsum_congr (fun j hj => by rw [sRowOf_const 1 ings j hj]; grind)
    have e1 : vsum ings.length (fun j => sRowOf (fun _ => -1) ings j * x j) = -vsum ings.length x := by
      rw [← vsum_neg]; exact vsum_congr (fun j hj => by rw [sRowOf_const (-1) ings j hj]; grind)
    rw [e0] at r0; rw [e1] at r1; grind
  have hS : 0 < vsum ings.length μ := symMassBox_sum_pos hsum hτ (fun j hj => (hμ j hj).2.1)
  apply bandCompliant_of_rows (checkYieldGuard_sound _ hg)
    (normalized_nonneg ings μ hS (fun j hj => (hμ j hj).1))
  apply bandRows_of_ratios hS
  intro i hi hsh
  have r := hAx i hi
  simp only [buildScaleSlabLP, hsh, ↓reduceIte, mulVec, dot_eq_vsum, scaleShift] at r
  exact symMassBox_ratio_ge hsum hτ (fun j hj => (hμ j hj).2) r

/-- A usable weighing spec: positive batch mass, one non-negative tolerance per line with
    `∑ τ < 1`, and a non-negative seasoning band. -/
def checkScaleValid (ings : List SlabIngredientBox) (scale : ScaleSpec) : Bool :=
  decide (0 < scale.batchMassKg) && scale.taus.length == ings.length &&
  scale.taus.all (fun t => decide (0 ≤ t)) &&
  decide (vsum ings.length (Vec.ofList scale.taus) < 1) && decide (0 ≤ scale.seasoningBand)

/-- Optimal certificate for the scale-robust LP, with valid inputs and tolerances.

    Weighing domain (P5-03): the box `[x j - τ j, x j + τ j]` is the physical weighing set
    exactly when `x j ≥ τ j` for every `j`. When `0 ≤ x j < τ j` (with `τ j > 0`) the box
    includes negative masses the plant can never weigh, so the shift is conservatively
    sufficient, not exact; set `τ j = 0` for a zero-use ingredient. LP optimality is over the
    shifted 24-row LP, not over the clipped physical box. -/
def checkScaleSlabOptimal (lim : FSISLimits) (ings : List SlabIngredientBox) (scale : ScaleSpec)
    (cert : PrimalDualCert) : Bool :=
  let lp := buildScaleSlabLP lim ings scale.taus scale.seasoningBand
  checkSlabBlendValid lim (slabBlendOf ings (Vec.ofList cert.primal)) &&
  checkScaleValid ings scale &&
  checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkScaleSlabOptimal_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {scale : ScaleSpec} {cert : PrimalDualCert}
    (h : checkScaleSlabOptimal lim ings scale cert = true) :
    (∀ μ : Vec, (∀ j < ings.length, 0 ≤ μ j ∧
        Vec.ofList cert.primal j - Vec.ofList scale.taus j ≤ μ j ∧
        μ j ≤ Vec.ofList cert.primal j + Vec.ofList scale.taus j) →
      SlabBandCompliant lim scale.seasoningBand
        (slabBlendOf ings (fun j => μ j / vsum ings.length μ))) ∧
    cert.primalObj = slabLpCost ings (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, (∀ j < ings.length, 0 ≤ x' j) →
      (∀ i < scaleM, (buildScaleSlabLP lim ings scale.taus scale.seasoningBand).b i ≤
        mulVec (buildScaleSlabLP lim ings scale.taus scale.seasoningBand).A ings.length x' i) →
      slabLpCost ings (Vec.ofList cert.primal) ≤ slabLpCost ings x' + cert.epsilon := by
  simp only [checkScaleSlabOptimal, checkScaleValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hv, ⟨⟨⟨_, _⟩, hτ⟩, _⟩⟩, hpd⟩ := h
  have hs := checkPrimalDual_sound hpd
  have hg : checkYieldGuard lim.cookYield = true := by
    simp only [checkSlabBlendValid, Bool.and_eq_true] at hv; exact hv.1.1.1.1
  exact ⟨scaleSlabLP_feasible_sound hg hτ hs.2.1, checkPrimalDual_primalObj hpd, hs.2.2⟩

/-! ## Plant batch sheets (discretized kg masses) -/

/-- Normalized batch fractions `M j / ∑ M`. -/
def batchBlend (ings : List SlabIngredientBox) (masses : List Rat) : SlabBlend :=
  slabBlendOf ings (fun j => Vec.ofList masses j / vsum ings.length (Vec.ofList masses))

/-- Every shifted realized row holds at the worst weighing in
    `[M j - B τ j, M j + B τ j]` (kg), by ratio clearing. -/
def checkPlantRows (lim : FSISLimits) (ings : List SlabIngredientBox) (scale : ScaleSpec)
    (masses : List Rat) : Bool :=
  allLt scaleM (fun i => !isShifted i ||
    decide (0 ≤ vsum ings.length (fun j =>
      lowerTerm (sRowOf (realRow lim scale.seasoningBand i).1 ings j -
          (realRow lim scale.seasoningBand i).2)
        (Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j)
        (Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j))))

/-- Input validity for a plant batch sheet: one non-negative mass per line, masses summing to
    the declared batch mass, a valid weighing spec and a valid normalized blend. -/
def checkPlantInputsValid (lim : FSISLimits) (ings : List SlabIngredientBox) (scale : ScaleSpec)
    (masses : List Rat) : Bool :=
  masses.length == ings.length && checkScaleValid ings scale &&
  masses.all (fun m => decide (0 ≤ m)) &&
  decide (vsum ings.length (Vec.ofList masses) = scale.batchMassKg) &&
  checkSlabBlendValid lim (batchBlend ings masses)

/-- Plant batch sheet check: valid inputs, exact target seasoning on the sheet, positive
    minimum batch mass, and every shifted row at the worst weighing in `[M j - B τ j,
    M j + B τ j]` kg. Compliance is against the modeled baseline limits `lim` (for `defaultFSISLimits`: encoded 9 CFR 319.180 / 318.22 / 424.21 limits plus house specifications, under moisture-only cook shrink and the SPEC.md §5/§8 exclusions).

    Weighing domain (P5-03): exact when `M j ≥ B τ j` for every `j`; conservatively sufficient
    when `0 ≤ M j < B τ j` (the interval then includes unweighable negative masses). Set
    `τ j = 0` for a zero-use ingredient. Fractional semantics only: no grid or device binding
    (see `checkDesignatedPlantSheet`). -/
def checkPlantBatch (lim : FSISLimits) (ings : List SlabIngredientBox) (scale : ScaleSpec)
    (masses : List Rat) : Bool :=
  checkPlantInputsValid lim ings scale masses &&
  decide (roleSum .seasoning (batchBlend ings masses).toBlend = lim.seasoningTarget) &&
  decide (0 < vsum ings.length (fun j =>
    Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j)) &&
  checkPlantRows lim ings scale masses

def evaluatePlantBatch (lim : FSISLimits) (ings : List SlabIngredientBox) (scale : ScaleSpec)
    (masses : List Rat) : Verdict :=
  if checkPlantInputsValid lim ings scale masses = false then .invalid
  else if checkPlantBatch lim ings scale masses then .verified
  else .indeterminate

theorem evaluatePlantBatch_length_mismatch (lim : FSISLimits) (ings : List SlabIngredientBox)
    (scale : ScaleSpec) (masses : List Rat) (hlen : masses.length ≠ ings.length) :
    evaluatePlantBatch lim ings scale masses = .invalid := by
  unfold evaluatePlantBatch; simp [checkPlantInputsValid, hlen]

/-- **Plant batch soundness.** A passing batch sheet stays compliant (with realized seasoning in
    the band) for every actual weighing within `±B τ j` kg of each sheet mass, every residual-slab
    realization and every yield in the interval. -/
theorem checkPlantBatch_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {scale : ScaleSpec} {masses : List Rat} (h : checkPlantBatch lim ings scale masses = true) :
    ∀ m : Vec, (∀ j < ings.length, 0 ≤ m j ∧
        Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j) →
      SlabBandCompliant lim scale.seasoningBand
        (slabBlendOf ings (fun j => m j / vsum ings.length m)) := by
  intro m hm
  simp only [checkPlantBatch, checkPlantInputsValid, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hv⟩, _⟩, hpos⟩, hrows⟩ := h
  have hS : 0 < vsum ings.length m := by
    have := vsum_le (fun j hj => (hm j hj).2.1); grind
  apply bandCompliant_of_rows (checkSlabBlendValid_yieldGuard hv)
    (normalized_nonneg ings m hS (fun j hj => (hm j hj).1))
  apply bandRows_of_ratios hS
  intro i hi hsh
  have r := allLt_sound hrows i hi
  simp only [hsh, Bool.not_true, Bool.false_or, decide_eq_true_eq] at r
  exact massBox_ratio_ge ⟨fun j hj => (hm j hj).2, hS⟩ r

theorem evaluatePlantBatch_verified_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {scale : ScaleSpec} {masses : List Rat}
    (h : evaluatePlantBatch lim ings scale masses = .verified) :
    checkPlantBatch lim ings scale masses = true := by
  unfold evaluatePlantBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem ofList_nonneg_of_all {l : List Rat} (h : l.all (fun t => decide (0 ≤ t)) = true)
    (j : Nat) : 0 ≤ Vec.ofList l j := by
  simp only [Vec.ofList, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact Rat.le_refl
  | some v => exact h v (List.mem_of_getElem? hj)

/-- **Non-vacuity.** A passing batch sheet lies in its own weighing box (`m := Vec.ofList
    masses`), so `checkPlantBatch_sound` is never vacuously true. -/
theorem checkPlantBatch_nonempty {lim : FSISLimits} {ings : List SlabIngredientBox}
    {scale : ScaleSpec} {masses : List Rat} (h : checkPlantBatch lim ings scale masses = true) :
    let m := Vec.ofList masses
    ∀ j < ings.length, 0 ≤ m j ∧ m j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
      m j ≤ m j + scale.batchMassKg * Vec.ofList scale.taus j := by
  intro m j _
  simp only [checkPlantBatch, checkPlantInputsValid, checkScaleValid, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, ⟨⟨⟨⟨hB, _⟩, hτ⟩, _⟩, _⟩⟩, hm⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have h0 : 0 ≤ scale.batchMassKg * Vec.ofList scale.taus j :=
    Rat.mul_nonneg (Rat.le_of_lt hB) (ofList_nonneg_of_all hτ j)
  exact ⟨ofList_nonneg_of_all hm j, by grind, by grind⟩

/-! ## Designated benchmark plant sheet (P5-02) -/

/-- Every mass is a multiple of `1 / gridDen` kg. -/
def checkOnGrid (gridDen : Nat) (masses : List Rat) : Bool :=
  masses.all (fun m => decide ((m * gridDen).den = 1))

/-- The designated weighing spec: 100 kg batch, ±50 g on the three majors and ±10 g on the three
    minors (ordered beef, pork, water, SPI, salt, seasoning), realized seasoning band ±0.05%. -/
def designatedScale : ScaleSpec := defaultScale

theorem designatedScale_eq : designatedScale = defaultScale := rfl

theorem designatedScale_values :
    designatedScale.batchMassKg = 100 ∧
    designatedScale.taus = [5/10000, 5/10000, 5/10000, 1/10000, 1/10000, 1/10000] ∧
    designatedScale.seasoningBand = 5/10000 := ⟨rfl, rfl, rfl⟩

/-- The weighing spec is exactly the designated one. -/
def isDesignatedScale (scale : ScaleSpec) : Bool :=
  decide (scale.batchMassKg = 100) && decide (scale.taus = defaultScale.taus) &&
  decide (scale.seasoningBand = 5/10000)

/-- Designated sheet: designated scale, six lines, masses on the 0.1 kg grid, and the generic
    `checkPlantBatch`. -/
def checkDesignatedPlantSheet (lim : FSISLimits) (ings : List SlabIngredientBox)
    (scale : ScaleSpec) (masses : List Rat) : Bool :=
  isDesignatedScale scale && decide (ings.length = 6) && checkOnGrid 10 masses &&
  checkPlantBatch lim ings scale masses

/-- `.invalid` on malformed inputs, an off-grid sheet, a non-designated scale or a line count
    other than six; `.verified` when `checkDesignatedPlantSheet` passes. -/
def evaluateDesignatedPlantSheet (lim : FSISLimits) (ings : List SlabIngredientBox)
    (scale : ScaleSpec) (masses : List Rat) : Verdict :=
  if !checkPlantInputsValid lim ings scale masses || !checkOnGrid 10 masses ||
      !isDesignatedScale scale || !decide (ings.length = 6) then .invalid
  else if checkDesignatedPlantSheet lim ings scale masses then .verified
  else .indeterminate

theorem checkDesignatedPlantSheet_sound {lim : FSISLimits} {ings : List SlabIngredientBox}
    {scale : ScaleSpec} {masses : List Rat}
    (h : checkDesignatedPlantSheet lim ings scale masses = true) :
    scale = designatedScale ∧ ings.length = 6 ∧ checkOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < ings.length, 0 ≤ m j ∧
        Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j) →
      SlabBandCompliant lim scale.seasoningBand
        (slabBlendOf ings (fun j => m j / vsum ings.length m)) := by
  simp only [checkDesignatedPlantSheet, isDesignatedScale, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hB, hτ⟩, hband⟩, hlen⟩, hgrid⟩, hpb⟩ := h
  refine ⟨?_, hlen, hgrid, checkPlantBatch_sound hpb⟩
  cases scale
  simp only at hB hτ hband
  subst hB hτ hband
  rfl

theorem evaluateDesignatedPlantSheet_verified_sound {lim : FSISLimits}
    {ings : List SlabIngredientBox} {scale : ScaleSpec} {masses : List Rat}
    (h : evaluateDesignatedPlantSheet lim ings scale masses = .verified) :
    checkDesignatedPlantSheet lim ings scale masses = true := by
  unfold evaluateDesignatedPlantSheet at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-! ## Checked guardband entry point (P5-07) -/

/-- Non-negative margins whose tightened limits still pass the yield guard and limit checks. -/
def checkMarginsValid (lim : FSISLimits) (m : MarginSpec) : Bool :=
  checkMarginsNonneg m && checkYieldGuard (tightenLimits lim m).cookYield &&
    checkLimitsValid (tightenLimits lim m)

/-- Guardbanded plant verdict: `.invalid` on invalid margins, else the generic verdict under
    `tightenLimits lim m`. -/
def evaluateGuardbandedPlantBatch (lim : FSISLimits) (m : MarginSpec)
    (ings : List SlabIngredientBox) (scale : ScaleSpec) (masses : List Rat) : Verdict :=
  if checkMarginsValid lim m = false then .invalid
  else evaluatePlantBatch (tightenLimits lim m) ings scale masses

/-- A `.verified` guardbanded sheet is compliant under the baseline limits `lim` themselves
    (not only the tightened ones), for every weighing in tolerance, every slab realization and
    every yield in `lim.cookYield`. -/
theorem evaluateGuardbandedPlantBatch_verified_sound {lim : FSISLimits} {m : MarginSpec}
    {ings : List SlabIngredientBox} {scale : ScaleSpec} {masses : List Rat}
    (h : evaluateGuardbandedPlantBatch lim m ings scale masses = .verified) :
    ∀ μ : Vec, (∀ j < ings.length, 0 ≤ μ j ∧
        Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j ≤ μ j ∧
        μ j ≤ Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j) →
      SlabBandCompliant lim scale.seasoningBand
        (slabBlendOf ings (fun j => μ j / vsum ings.length μ)) := by
  intro μ hμ
  unfold evaluateGuardbandedPlantBatch at h
  split at h
  · cases h
  · rename_i hv
    have hm : checkMarginsNonneg m = true := by
      simp only [checkMarginsValid, Bool.and_eq_true, Bool.not_eq_false] at hv
      exact hv.1.1
    exact tightenLimits_monotone_band hm
      (checkPlantBatch_sound (evaluatePlantBatch_verified_sound h) μ hμ)

end RobustFormulation
