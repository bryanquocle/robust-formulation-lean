import RobustFormulation.Types

/-!
# Box-robust compliance (SPEC.md §1–§3, theorem 1)

A blend is a list of `(ingredient box, raw weight)` lines. A *realization* assigns every
line a concrete composition inside its supplier COA box. `Compliant` states the finished
product limits for one realization and one cook yield `Y`, in finished-product terms
(division by `Y`, moisture-only cook shrink). `RobustEndpoints` is the finite set of
worst-case endpoint inequalities. `boxRobust` proves that the endpoints imply compliance
for every realization in the box and every `Y` in the cook-yield interval.
-/

namespace RobustFormulation

/-! ## Intervals and signed worst-case endpoints -/

/-- Membership of a concrete composition value `x` inside COA interval `iv`. -/
def inInterval (x : Rat) (iv : Interval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Worst-case upper endpoint for a signed coefficient `coeff * v` with `v ∈ iv`. -/
def worstCaseUpperCoeff (coeff : Rat) (iv : Interval) : Rat :=
  if coeff ≥ 0 then coeff * iv.hi else coeff * iv.lo

/-- Worst-case lower endpoint for a signed coefficient `coeff * v` with `v ∈ iv`. -/
def worstCaseLowerCoeff (coeff : Rat) (iv : Interval) : Rat :=
  if coeff ≥ 0 then coeff * iv.lo else coeff * iv.hi

theorem mul_le_worstCaseUpper {coeff v : Rat} {iv : Interval} (h : inInterval v iv) :
    coeff * v ≤ worstCaseUpperCoeff coeff iv := by
  unfold worstCaseUpperCoeff
  split
  · exact Rat.mul_le_mul_of_nonneg_left h.2 (by grind)
  · have hn : 0 ≤ -coeff := by grind
    have := Rat.mul_le_mul_of_nonneg_left h.1 hn
    grind

theorem worstCaseLower_le_mul {coeff v : Rat} {iv : Interval} (h : inInterval v iv) :
    worstCaseLowerCoeff coeff iv ≤ coeff * v := by
  unfold worstCaseLowerCoeff
  split
  · exact Rat.mul_le_mul_of_nonneg_left h.1 (by grind)
  · have hn : 0 ≤ -coeff := by grind
    have := Rat.mul_le_mul_of_nonneg_left h.2 hn
    grind

/-! ## Compositions and linear functionals -/

/-- One realized ingredient composition (mass fractions). -/
structure Comp where
  fat : Rat
  moisture : Rat
  protein : Rat
  salt : Rat
  deriving Repr, DecidableEq

/-- A realized composition lies inside an ingredient's COA box. -/
def Comp.InBox (c : Comp) (ing : IngredientBox) : Prop :=
  inInterval c.fat ing.fat ∧ inInterval c.moisture ing.moisture ∧
    inInterval c.protein ing.protein ∧ inInterval c.salt ing.salt

/-- Coefficients of a linear functional on one composition. -/
structure LinCoeff where
  f : Rat
  w : Rat
  p : Rat
  s : Rat

def LinCoeff.eval (k : LinCoeff) (c : Comp) : Rat :=
  k.f * c.fat + k.w * c.moisture + k.p * c.protein + k.s * c.salt

def LinCoeff.upper (k : LinCoeff) (ing : IngredientBox) : Rat :=
  worstCaseUpperCoeff k.f ing.fat + worstCaseUpperCoeff k.w ing.moisture +
    worstCaseUpperCoeff k.p ing.protein + worstCaseUpperCoeff k.s ing.salt

def LinCoeff.lower (k : LinCoeff) (ing : IngredientBox) : Rat :=
  worstCaseLowerCoeff k.f ing.fat + worstCaseLowerCoeff k.w ing.moisture +
    worstCaseLowerCoeff k.p ing.protein + worstCaseLowerCoeff k.s ing.salt

theorem LinCoeff.eval_le_upper (k : LinCoeff) {c : Comp} {ing : IngredientBox}
    (h : c.InBox ing) : k.eval c ≤ k.upper ing := by
  have h1 := mul_le_worstCaseUpper (coeff := k.f) h.1
  have h2 := mul_le_worstCaseUpper (coeff := k.w) h.2.1
  have h3 := mul_le_worstCaseUpper (coeff := k.p) h.2.2.1
  have h4 := mul_le_worstCaseUpper (coeff := k.s) h.2.2.2
  unfold LinCoeff.eval LinCoeff.upper
  grind

theorem LinCoeff.lower_le_eval (k : LinCoeff) {c : Comp} {ing : IngredientBox}
    (h : c.InBox ing) : k.lower ing ≤ k.eval c := by
  have h1 := worstCaseLower_le_mul (coeff := k.f) h.1
  have h2 := worstCaseLower_le_mul (coeff := k.w) h.2.1
  have h3 := worstCaseLower_le_mul (coeff := k.p) h.2.2.1
  have h4 := worstCaseLower_le_mul (coeff := k.s) h.2.2.2
  unfold LinCoeff.eval LinCoeff.lower
  grind

/-! ## Blends, realizations and weighted sums -/

/-- A raw formulation: each line is an ingredient box and its raw batch weight fraction. -/
abbrev Blend := List (IngredientBox × Rat)

/-- `r` assigns each blend line, in order, a composition inside that line's COA box. -/
def Realizes : Blend → List Comp → Prop
  | [], [] => True
  | l :: ls, c :: cs => c.InBox l.1 ∧ Realizes ls cs
  | _, _ => False

/-- Raw-batch total of a per-ingredient linear functional under realization `r`. -/
def realSum (κ : IngredientBox → LinCoeff) : Blend → List Comp → Rat
  | (ing, x) :: ls, c :: cs => x * (κ ing).eval c + realSum κ ls cs
  | _, _ => 0

/-- Worst-case (largest) raw-batch total over the COA box. -/
def upperSum (κ : IngredientBox → LinCoeff) : Blend → Rat
  | [] => 0
  | (ing, x) :: ls => x * (κ ing).upper ing + upperSum κ ls

/-- Worst-case (smallest) raw-batch total over the COA box. -/
def lowerSum (κ : IngredientBox → LinCoeff) : Blend → Rat
  | [] => 0
  | (ing, x) :: ls => x * (κ ing).lower ing + lowerSum κ ls

/-- Raw weight of all lines with a given role (no COA uncertainty). -/
def roleSum (role : IngredientRole) : Blend → Rat
  | [] => 0
  | (ing, x) :: ls => (if ing.role = role then x else 0) + roleSum role ls

/-- Total raw weight of the blend. -/
def weightSum : Blend → Rat
  | [] => 0
  | (_, x) :: ls => x + weightSum ls

def WeightsNonneg (b : Blend) : Prop := ∀ l ∈ b, 0 ≤ l.2

theorem realSum_le_upperSum (κ : IngredientBox → LinCoeff) :
    ∀ (b : Blend) (r : List Comp), WeightsNonneg b → Realizes b r →
      realSum κ b r ≤ upperSum κ b
  | [], [], _, _ => by simp [realSum, upperSum]
  | [], _ :: _, _, hr => by simp [Realizes] at hr
  | _ :: _, [], _, hr => by simp [Realizes] at hr
  | (ing, x) :: ls, c :: cs, hw, hr => by
      have hx : 0 ≤ x := hw (ing, x) (by simp)
      have hls : WeightsNonneg ls := fun l hl => hw l (by simp [hl])
      have ih := realSum_le_upperSum κ ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left ((κ ing).eval_le_upper hr.1) hx
      simp only [realSum, upperSum]
      grind

theorem lowerSum_le_realSum (κ : IngredientBox → LinCoeff) :
    ∀ (b : Blend) (r : List Comp), WeightsNonneg b → Realizes b r →
      lowerSum κ b ≤ realSum κ b r
  | [], [], _, _ => by simp [realSum, lowerSum]
  | [], _ :: _, _, hr => by simp [Realizes] at hr
  | _ :: _, [], _, hr => by simp [Realizes] at hr
  | (ing, x) :: ls, c :: cs, hw, hr => by
      have hx : 0 ≤ x := hw (ing, x) (by simp)
      have hls : WeightsNonneg ls := fun l hl => hw l (by simp [hl])
      have ih := lowerSum_le_realSum κ ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left ((κ ing).lower_le_eval hr.1) hx
      simp only [realSum, lowerSum]
      grind

/-- `realSum` is linear in the coefficient family. -/
theorem realSum_lin (κ κ1 κ2 κ3 : IngredientBox → LinCoeff) (a : Rat)
    (h : ∀ ing c, (κ ing).eval c = (κ1 ing).eval c + (κ2 ing).eval c + a * (κ3 ing).eval c) :
    ∀ (b : Blend) (r : List Comp),
      realSum κ b r = realSum κ1 b r + realSum κ2 b r + a * realSum κ3 b r
  | [], [] => by simp only [realSum]; grind
  | [], _ :: _ => by simp only [realSum]; grind
  | _ :: _, [] => by simp only [realSum]; grind
  | (ing, x) :: ls, c :: cs => by
      have ih := realSum_lin κ κ1 κ2 κ3 a h ls cs
      have hc := h ing c
      simp only [realSum]
      rw [hc, ih]
      grind

/-! ## Coefficient families for the SPEC totals -/

def fatK : IngredientBox → LinCoeff := fun _ => ⟨1, 0, 0, 0⟩
def moistureK : IngredientBox → LinCoeff := fun _ => ⟨0, 1, 0, 0⟩
def proteinK : IngredientBox → LinCoeff := fun _ => ⟨0, 0, 1, 0⟩
def saltK : IngredientBox → LinCoeff := fun _ => ⟨0, 0, 0, 1⟩
def zeroK : IngredientBox → LinCoeff := fun _ => ⟨0, 0, 0, 0⟩

/-- Protein contributed by 9 CFR 318.22 Group 2 ingredients. -/
def group2ProteinK : IngredientBox → LinCoeff :=
  fun ing => ⟨0, 0, if ing.proteinGroup = .group2 then 1 else 0, 0⟩

/-- Protein contributed by every ingredient that is not Group 2. -/
def nonGroup2ProteinK : IngredientBox → LinCoeff :=
  fun ing => ⟨0, 0, if ing.proteinGroup = .group2 then 0 else 1, 0⟩

/-- Branch 1 functional: `F + W - 4P`. -/
def branch1K : IngredientBox → LinCoeff := fun _ => ⟨1, 1, -4, 0⟩

/-- Branch 2 functional: `F + W - 4(P - P2)`. -/
def branch2K : IngredientBox → LinCoeff :=
  fun ing => ⟨1, 1, if ing.proteinGroup = .group2 then 0 else -4, 0⟩

theorem realSum_branch1 (b : Blend) (r : List Comp) :
    realSum branch1K b r =
      realSum fatK b r + realSum moistureK b r + (-4) * realSum proteinK b r :=
  realSum_lin _ _ _ _ _ (fun _ _ => by simp only [LinCoeff.eval, branch1K, fatK, moistureK, proteinK]; grind) b r

theorem realSum_protein_split (b : Blend) (r : List Comp) :
    realSum proteinK b r =
      realSum nonGroup2ProteinK b r + realSum group2ProteinK b r + 0 * realSum zeroK b r :=
  realSum_lin _ _ _ _ _ (fun ing _ => by
    simp only [LinCoeff.eval, proteinK, nonGroup2ProteinK, group2ProteinK, zeroK]
    by_cases hg : ing.proteinGroup = .group2 <;> simp [hg] <;> grind) b r

theorem realSum_branch2 (b : Blend) (r : List Comp) :
    realSum branch2K b r =
      realSum fatK b r + realSum moistureK b r + (-4) * realSum nonGroup2ProteinK b r :=
  realSum_lin _ _ _ _ _ (fun ing _ => by
    simp only [LinCoeff.eval, branch2K, fatK, moistureK, nonGroup2ProteinK]
    by_cases hg : ing.proteinGroup = .group2 <;> simp [hg] <;> grind) b r

/-! ## Finished-product compliance -/

/-- Finished added water per 9 CFR 318.22(b), from raw totals and cook yield `Y`:
    `AW = W_fin - 4 (P_fin - max(0, P2_fin - g))`, with `W_fin = (W - (1 - Y))/Y`. -/
def addedWater318 (W P P2 Y g : Rat) : Rat :=
  let P2fin := P2 / Y
  let excess := if P2fin ≤ g then 0 else P2fin - g
  (W - (1 - Y)) / Y - 4 * (P / Y - excess)

/-- Finished-product compliance for realization `r` at cook yield `Y` (SPEC.md §1–§2).
    Finished fractions use moisture-only cook shrink: `F/Y`, `(W - (1 - Y))/Y`, `P/Y`,
    `P2/Y`, `S/Y`. Added water follows 9 CFR 318.22(b) (`addedWater318`). The poultry cap is
    9 CFR 319.180(a); `1 - Y ≤ W` is shrink coverage (`W_fin ≥ 0`, RT-04). -/
def Compliant (lim : FSISLimits) (b : Blend) (r : List Comp) (Y : Rat) : Prop :=
  let F := realSum fatK b r
  let W := realSum moistureK b r
  let P := realSum proteinK b r
  let P2 := realSum group2ProteinK b r
  let S := realSum saltK b r
  WeightsNonneg b ∧ weightSum b = 1 ∧
  lim.minSkeletalMeat ≤ roleSum .skeletalMeat b ∧
  roleSum .poultryMeat b ≤ lim.maxPoultryExclWater * (1 - roleSum .waterIce b) ∧
  roleSum .seasoning b = lim.seasoningTarget ∧
  roleSum .binderSPI b / Y ≤ lim.maxFinishedSPI ∧
  F / Y ≤ lim.maxFat ∧
  F / Y + addedWater318 W P P2 Y lim.group2Allowance ≤ lim.maxFatPlusAddedWater ∧
  lim.minProtein ≤ P / Y ∧
  lim.minSalt ≤ S / Y ∧ S / Y ≤ lim.maxSalt ∧
  1 - Y ≤ W

/-! ## Worst-case endpoint conditions -/

/-- `v ≤ α + β·Y` at both ends of the yield interval. -/
def AffineUpper (v α β : Rat) (iv : Interval) : Prop :=
  v ≤ α + β * iv.lo ∧ v ≤ α + β * iv.hi

/-- `α + β·Y ≤ v` at both ends of the yield interval. -/
def AffineLower (v α β : Rat) (iv : Interval) : Prop :=
  α + β * iv.lo ≤ v ∧ α + β * iv.hi ≤ v

theorem AffineUpper.at {v α β Y : Rat} {iv : Interval}
    (h : AffineUpper v α β iv) (hY : inInterval Y iv) : v ≤ α + β * Y := by
  by_cases hβ : 0 ≤ β
  · have := Rat.mul_le_mul_of_nonneg_left hY.1 hβ
    grind [AffineUpper]
  · have hn : 0 ≤ -β := by grind
    have := Rat.mul_le_mul_of_nonneg_left hY.2 hn
    grind [AffineUpper]

theorem AffineLower.at {v α β Y : Rat} {iv : Interval}
    (h : AffineLower v α β iv) (hY : inInterval Y iv) : α + β * Y ≤ v := by
  by_cases hβ : 0 ≤ β
  · have := Rat.mul_le_mul_of_nonneg_left hY.2 hβ
    grind [AffineLower]
  · have hn : 0 ≤ -β := by grind
    have := Rat.mul_le_mul_of_nonneg_left hY.1 hn
    grind [AffineLower]

/-- The finite worst-case endpoint conditions a robust blend must meet. Every
    COA-dependent total is taken at its worst box endpoint and every yield-dependent
    limit at both yield extremes. Branch constants follow from clearing `Y > 0`:
    branch 1 `F + W - 4P ≤ 1 + (L - 1)Y`, branch 2 `F + W - 4(P - P2) ≤ 1 + (L - 1 + 4g)Y`. -/
structure RobustEndpoints (lim : FSISLimits) (b : Blend) : Prop where
  yieldPos : 0 < lim.cookYield.lo
  yieldLeHi : lim.cookYield.lo ≤ lim.cookYield.hi
  yieldHiLeOne : lim.cookYield.hi ≤ 1
  weightsNonneg : WeightsNonneg b
  weightSumOne : weightSum b = 1
  meat : lim.minSkeletalMeat ≤ roleSum .skeletalMeat b
  poultry : roleSum .poultryMeat b ≤ lim.maxPoultryExclWater * (1 - roleSum .waterIce b)
  seasoning : roleSum .seasoning b = lim.seasoningTarget
  spi : AffineUpper (roleSum .binderSPI b) 0 lim.maxFinishedSPI lim.cookYield
  fat : AffineUpper (upperSum fatK b) 0 lim.maxFat lim.cookYield
  branch1 : AffineUpper (upperSum branch1K b) 1 (lim.maxFatPlusAddedWater - 1) lim.cookYield
  branch2 : AffineUpper (upperSum branch2K b) 1
    (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) lim.cookYield
  protein : AffineLower (lowerSum proteinK b) 0 lim.minProtein lim.cookYield
  saltLo : AffineLower (lowerSum saltK b) 0 lim.minSalt lim.cookYield
  saltHi : AffineUpper (upperSum saltK b) 0 lim.maxSalt lim.cookYield
  shrink : AffineLower (lowerSum moistureK b) 1 (-1) lim.cookYield

/-! ## Division helpers (core Lean has no `div_le_iff` for `Rat`) -/

theorem div_le_of_le_mul {A c Y : Rat} (hY : 0 < Y) (h : A ≤ c * Y) : A / Y ≤ c := by
  have hinv : 0 ≤ Y⁻¹ := by have := Rat.inv_pos.mpr hY; grind
  have hm := Rat.mul_le_mul_of_nonneg_right h hinv
  have hc : Y * Y⁻¹ = 1 := Rat.mul_inv_cancel Y (by grind)
  rw [Rat.div_def]
  grind

theorem le_div_of_mul_le {A c Y : Rat} (hY : 0 < Y) (h : c * Y ≤ A) : c ≤ A / Y := by
  have hinv : 0 ≤ Y⁻¹ := by have := Rat.inv_pos.mpr hY; grind
  have hm := Rat.mul_le_mul_of_nonneg_right h hinv
  have hc : Y * Y⁻¹ = 1 := Rat.mul_inv_cancel Y (by grind)
  rw [Rat.div_def]
  grind

/-! ## Theorem 1: BoxRobust -/

/-- **BoxRobust** (SPEC.md §3.1). If the worst-case endpoint conditions hold, the blend is
    finished-product compliant for every realization inside the COA box and every cook
    yield in `[Y_lo, Y_hi]`, under both 9 CFR 318.22(b) added-water branches. -/
theorem boxRobust {lim : FSISLimits} {b : Blend} (hE : RobustEndpoints lim b) :
    ∀ (r : List Comp) (Y : Rat), Realizes b r → inInterval Y lim.cookYield →
      Compliant lim b r Y := by
  intro r Y hr hY
  have hYpos : 0 < Y := by have := hE.yieldPos; have := hY.1; grind
  have hw := hE.weightsNonneg
  -- worst-case totals bound the realized totals
  have hF := realSum_le_upperSum fatK b r hw hr
  have hB1 := realSum_le_upperSum branch1K b r hw hr
  have hB2 := realSum_le_upperSum branch2K b r hw hr
  have hP := lowerSum_le_realSum proteinK b r hw hr
  have hSlo := lowerSum_le_realSum saltK b r hw hr
  have hShi := realSum_le_upperSum saltK b r hw hr
  have hWlo := lowerSum_le_realSum moistureK b r hw hr
  have eW := hE.shrink.at hY
  -- yield-interval endpoints bound the limit at this yield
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
  · -- fat + added water, both 318.22(b) branches
    have hinv : Y * Y⁻¹ = 1 := Rat.mul_inv_cancel Y (by grind)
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

end RobustFormulation
