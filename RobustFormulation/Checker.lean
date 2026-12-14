import RobustFormulation.Types
import RobustFormulation.BoxRobust
import RobustFormulation.Certificates

/-!
# Computable checkers and their soundness (SPEC.md §3 theorem 4, §4)

Every checker is a `Bool` function that runs on exact rationals (no floating point).
Each comes with a theorem saying what a `true` answer proves.
-/

namespace RobustFormulation

/-- Computable Boolean check that an interval satisfies `lo ≤ hi`. -/
def checkIntervalValid (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi)

/-- Soundness of `checkIntervalValid`: passing the Boolean check proves `iv.lo ≤ iv.hi`. -/
theorem checkIntervalValid_sound (iv : Interval) :
    checkIntervalValid iv = true → iv.lo ≤ iv.hi :=
  of_decide_eq_true

/-! ## Input validity (`invalid` verdict) -/

/-- Cook-yield guard `0 < Y_lo ≤ Y_hi ≤ 1`. `0 < Y_lo` is what the finished-product
    division needs; `Y_hi ≤ 1` rules out a cook that gains mass. -/
def checkYieldGuard (iv : Interval) : Bool :=
  decide (0 < iv.lo) && decide (iv.lo ≤ iv.hi) && decide (iv.hi ≤ 1)

theorem checkYieldGuard_sound (iv : Interval) :
    checkYieldGuard iv = true → 0 < iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi ≤ 1 := by
  simp only [checkYieldGuard, Bool.and_eq_true, decide_eq_true_eq]
  intro h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- COA fraction interval inside `[0, 1]` with `lo ≤ hi` (G-01). -/
def checkUnitInterval (iv : Interval) : Bool :=
  decide (0 ≤ iv.lo) && decide (iv.lo ≤ iv.hi) && decide (iv.hi ≤ 1)

/-- Protein interval is exactly `[0, 0]`. -/
def proteinFree (ing : IngredientBox) : Bool :=
  decide (ing.protein.lo = 0) && decide (ing.protein.hi = 0)

/-- Role-to-protein-group consistency per 9 CFR 318.22(a)(2)–(3) (RT-01). -/
def roleGroupValid (ing : IngredientBox) : Bool :=
  match ing.role with
  | .skeletalMeat => ing.proteinGroup == .group1
  | .poultryMeat => ing.proteinGroup == .group1
  | .binderSPI => ing.proteinGroup == .group2
  | .waterIce => ing.proteinGroup == .none && proteinFree ing
  | .salt => ing.proteinGroup == .none && proteinFree ing
  | .seasoning => ing.proteinGroup == .group2 || (ing.proteinGroup == .none && proteinFree ing)

/-- Per-line validity: nonnegative weight and cost, `[0, 1]` COA intervals (G-01), and
    role/protein-group consistency (RT-01). Any protein contributor is Group 2 unless it is
    Group 1 meat, so a `none` line must carry no protein (318.22(a)(3)). -/
def checkLineValid (l : IngredientBox × Rat) : Bool :=
  decide (0 ≤ l.2) && decide (0 ≤ l.1.costPerKg) &&
  checkUnitInterval l.1.fat && checkUnitInterval l.1.moisture &&
  checkUnitInterval l.1.protein && checkUnitInterval l.1.salt &&
  roleGroupValid l.1

/-- Two ingredient boxes carry identical metadata. -/
def sameMeta (a c : IngredientBox) : Bool :=
  a.role == c.role && a.proteinGroup == c.proteinGroup &&
  decide (a.fat = c.fat) && decide (a.moisture = c.moisture) &&
  decide (a.protein = c.protein) && decide (a.salt = c.salt) &&
  decide (a.costPerKg = c.costPerKg)

/-- Lines sharing an ingredient name must agree on all metadata (RT-02). Consistent split
    lots are allowed; they aggregate linearly. -/
def checkDuplicatesConsistent (b : Blend) : Bool :=
  b.all fun l1 => b.all fun l2 => l1.1.name != l2.1.name || sameMeta l1.1 l2.1

/-- Every limit fraction lies in `[0, 1]` and `minSalt ≤ maxSalt` (RT-05). -/
def checkLimitsValid (lim : FSISLimits) : Bool :=
  let unit (v : Rat) : Bool := decide (0 ≤ v) && decide (v ≤ 1)
  unit lim.maxFat && unit lim.maxFatPlusAddedWater && unit lim.minProtein &&
  unit lim.minSalt && unit lim.maxSalt && unit lim.seasoningTarget &&
  unit lim.maxFinishedSPI && unit lim.group2Allowance && unit lim.minSkeletalMeat &&
  unit lim.maxPoultryExclWater && decide (lim.minSalt ≤ lim.maxSalt)

/-- Whole-input validity: yield guard, limits, every line, duplicate names, weights sum to 1. -/
def checkValid (lim : FSISLimits) (b : Blend) : Bool :=
  checkYieldGuard lim.cookYield && checkLimitsValid lim && b.all checkLineValid &&
  checkDuplicatesConsistent b && decide (weightSum b = 1)

theorem checkValid_yieldGuard {lim : FSISLimits} {b : Blend} (h : checkValid lim b = true) :
    0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1 := by
  simp only [checkValid, Bool.and_eq_true] at h
  exact checkYieldGuard_sound _ h.1.1.1.1

theorem checkValid_weights {lim : FSISLimits} {b : Blend} (h : checkValid lim b = true) :
    WeightsNonneg b ∧ weightSum b = 1 := by
  simp only [checkValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun l hl => ?_, h.2⟩
  have := h.1.1.2 l hl
  simp only [checkLineValid, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1

/-! ## Robust compliance (`verified` verdict) -/

def affineUpperB (v α β : Rat) (iv : Interval) : Bool :=
  decide (v ≤ α + β * iv.lo) && decide (v ≤ α + β * iv.hi)

def affineLowerB (v α β : Rat) (iv : Interval) : Bool :=
  decide (α + β * iv.lo ≤ v) && decide (α + β * iv.hi ≤ v)

theorem affineUpperB_sound {v α β : Rat} {iv : Interval} (h : affineUpperB v α β iv = true) :
    AffineUpper v α β iv := by
  simp only [affineUpperB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem affineLowerB_sound {v α β : Rat} {iv : Interval} (h : affineLowerB v α β iv = true) :
    AffineLower v α β iv := by
  simp only [affineLowerB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Computable robust check: input validity plus every worst-case endpoint condition. -/
def checkRobust (lim : FSISLimits) (b : Blend) : Bool :=
  let Y := lim.cookYield
  checkValid lim b &&
  decide (lim.minSkeletalMeat ≤ roleSum .skeletalMeat b) &&
  decide (roleSum .poultryMeat b ≤ lim.maxPoultryExclWater * (1 - roleSum .waterIce b)) &&
  decide (roleSum .seasoning b = lim.seasoningTarget) &&
  affineUpperB (roleSum .binderSPI b) 0 lim.maxFinishedSPI Y &&
  affineUpperB (upperSum fatK b) 0 lim.maxFat Y &&
  affineUpperB (upperSum branch1K b) 1 (lim.maxFatPlusAddedWater - 1) Y &&
  affineUpperB (upperSum branch2K b) 1
    (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) Y &&
  affineLowerB (lowerSum proteinK b) 0 lim.minProtein Y &&
  affineLowerB (lowerSum saltK b) 0 lim.minSalt Y &&
  affineUpperB (upperSum saltK b) 0 lim.maxSalt Y &&
  affineLowerB (lowerSum moistureK b) 1 (-1) Y

theorem checkRobust_endpoints {lim : FSISLimits} {b : Blend}
    (h : checkRobust lim b = true) : RobustEndpoints lim b := by
  simp only [checkRobust, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hmeat⟩, hpoul⟩, hseas⟩, hspi⟩, hfat⟩, hb1⟩, hb2⟩, hp⟩, hslo⟩, hshi⟩,
    hshr⟩ := h
  have hw := checkValid_weights hv
  have hg := checkValid_yieldGuard hv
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

/-- **Checker soundness** (SPEC.md §3.4): `checkRobust = true` proves finished-product
    compliance for every COA realization in the box and every yield in `[Y_lo, Y_hi]`. -/
theorem checkRobust_sound {lim : FSISLimits} {b : Blend} (h : checkRobust lim b = true) :
    ∀ (r : List Comp) (Y : Rat), Realizes b r → inInterval Y lim.cookYield →
      Compliant lim b r Y :=
  boxRobust (checkRobust_endpoints h)

/-! ## LP certificate checkers -/

/-- `p j = true` for every `j < n`. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

theorem allBelow_sound {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ j < n, p j = true := by
  intro j hj
  simp only [allBelow, List.all_eq_true, List.mem_range] at h
  exact h j hj

/-- Checks a solver's primal-dual pair for `min cᵀx` s.t. `A x ≥ b`, `x ≥ 0`: both sides
    feasible, reported objectives equal the exact rational values, gap ≤ ε. Vector lengths
    must equal the stated dimensions (RT-07) and `ε ≥ 0` (RT-06). -/
def checkPrimalDual (m n : Nat) (A : Mat) (b c : Vec) (cert : PrimalDualCert) : Bool :=
  let x := Vec.ofList cert.primal
  let y := Vec.ofList cert.dual
  cert.primal.length == n && cert.dual.length == m && decide (0 ≤ cert.epsilon) &&
  allBelow n (fun j => decide (0 ≤ x j)) &&
  allBelow m (fun i => decide (0 ≤ y i)) &&
  allBelow m (fun i => decide (b i ≤ mulVec A n x i)) &&
  allBelow n (fun j => decide (vecMul m y A j ≤ c j)) &&
  decide (cert.primalObj = dot n c x) &&
  decide (cert.dualObj = dot m b y) &&
  decide (cert.primalObj - cert.dualObj ≤ cert.epsilon)

theorem checkPrimalDual_sound {m n : Nat} {A : Mat} {b c : Vec} {cert : PrimalDualCert}
    (h : checkPrimalDual m n A b c cert = true) :
    let x := Vec.ofList cert.primal
    (∀ j < n, 0 ≤ x j) ∧ (∀ i < m, b i ≤ mulVec A n x i) ∧
    ∀ x' : Vec, (∀ j < n, 0 ≤ x' j) → (∀ i < m, b i ≤ mulVec A n x' i) →
      dot n c x ≤ dot n c x' + cert.epsilon := by
  simp only [checkPrimalDual, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hx⟩, hy⟩, hp⟩, hd⟩, hpo⟩, hdo⟩, hgap⟩ := h
  have hx' := allBelow_sound hx
  have hy' := allBelow_sound hy
  have hp' := allBelow_sound hp
  have hd' := allBelow_sound hd
  simp only [decide_eq_true_eq] at hx' hy' hp' hd'
  refine ⟨hx', hp', ?_⟩
  exact epsOptimal m n A b c _ _ cert.epsilon hx' hy' hp' hd' (by grind)

/-- Checks a Farkas ray for `M x = b, x ≥ 0`: `yᵀM ≥ 0` and `yᵀb < 0`. -/
def checkFarkas (m n : Nat) (M : Mat) (b : Vec) (cert : FarkasCert) : Bool :=
  let y := Vec.ofList cert.ray
  cert.ray.length == m &&
  allBelow n (fun j => decide (0 ≤ vecMul m y M j)) && decide (dot m y b < 0)

theorem checkFarkas_sound {m n : Nat} {M : Mat} {b : Vec} {cert : FarkasCert}
    (h : checkFarkas m n M b cert = true) :
    ¬ ∃ x : Vec, (∀ j < n, 0 ≤ x j) ∧ (∀ i < m, mulVec M n x i = b i) := by
  simp only [checkFarkas, Bool.and_eq_true, decide_eq_true_eq] at h
  have hM := allBelow_sound h.1.2
  simp only [decide_eq_true_eq] at hM
  exact farkas m n M b _ hM h.2

/-- Checks an inequality-form Farkas ray for `A x ≥ b, x ≥ 0`:
    `y ≥ 0`, `yᵀA ≤ 0`, `yᵀb > 0`, and `ray.length = m`. -/
def checkFarkasIneq (m n : Nat) (A : Mat) (b : Vec) (cert : FarkasCert) : Bool :=
  let y := Vec.ofList cert.ray
  cert.ray.length == m &&
  allBelow m (fun i => decide (0 ≤ y i)) &&
  allBelow n (fun j => decide (vecMul m y A j ≤ 0)) && decide (0 < dot m y b)

theorem checkFarkasIneq_sound {m n : Nat} {A : Mat} {b : Vec} {cert : FarkasCert}
    (h : checkFarkasIneq m n A b cert = true) :
    ¬ ∃ x : Vec, (∀ j < n, 0 ≤ x j) ∧ (∀ i < m, b i ≤ mulVec A n x i) := by
  simp only [checkFarkasIneq, Bool.and_eq_true, decide_eq_true_eq] at h
  have hy := allBelow_sound h.1.1.2
  have hA := allBelow_sound h.1.2
  simp only [decide_eq_true_eq] at hy hA
  exact farkasIneq m n A b _ hy hA h.2

/-! ## Four-valued verdict -/

/-- `invalid` if the inputs fail validity, `verified` if the robust check passes,
    otherwise `indeterminate`. `infeasible` needs a checked Farkas certificate for the
    robust LP, which Phase 3 wires in. -/
def evaluate (lim : FSISLimits) (b : Blend) : Verdict :=
  if checkValid lim b = false then .invalid
  else if checkRobust lim b = true then .verified
  else .indeterminate

theorem evaluate_verified_sound {lim : FSISLimits} {b : Blend}
    (h : evaluate lim b = .verified) :
    ∀ (r : List Comp) (Y : Rat), Realizes b r → inInterval Y lim.cookYield →
      Compliant lim b r Y := by
  apply checkRobust_sound
  unfold evaluate at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluate_invalid_iff {lim : FSISLimits} {b : Blend} :
    evaluate lim b = .invalid ↔ checkValid lim b = false := by
  unfold evaluate
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> cases h
  · intro h
    simp [h]

/-! ## Frozen FSIS benchmark (RT-05) -/

/-- Robust check bound to the frozen `defaultFSISLimits`; callers cannot swap the limits. -/
def checkFrozenFSISBenchmark (b : Blend) : Bool := checkRobust defaultFSISLimits b

/-- Verdict bound to the frozen `defaultFSISLimits`. -/
def evaluateFrozenFSISBenchmark (b : Blend) : Verdict := evaluate defaultFSISLimits b

theorem checkFrozenFSISBenchmark_sound {b : Blend} (h : checkFrozenFSISBenchmark b = true) :
    ∀ (r : List Comp) (Y : Rat), Realizes b r → inInterval Y defaultFSISLimits.cookYield →
      Compliant defaultFSISLimits b r Y :=
  checkRobust_sound h

theorem evaluateFrozenFSISBenchmark_verified_sound {b : Blend}
    (h : evaluateFrozenFSISBenchmark b = .verified) :
    ∀ (r : List Comp) (Y : Rat), Realizes b r → inInterval Y defaultFSISLimits.cookYield →
      Compliant defaultFSISLimits b r Y :=
  evaluate_verified_sound h

/-- The shipped default limits pass the limit-domain check. -/
theorem defaultFSISLimits_limitsValid : checkLimitsValid defaultFSISLimits = true := by
  decide +kernel

/-- The shipped default limits pass the yield guard (`0 < 0.88 ≤ 0.92 ≤ 1`). -/
theorem defaultFSISLimits_yieldGuard : checkYieldGuard defaultFSISLimits.cookYield = true := by
  decide +kernel

end RobustFormulation
