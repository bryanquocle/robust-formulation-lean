import RobustFormulation.SlabCore
import RobustFormulation.Checker

/-!
# FDA CPG nutrition labeling, 21 CFR 101.9 / 101.12 / 101.54 / 101.61 / 101.13(h) (SPEC.md §10)

A third product category on the untouched, category-agnostic `SlabCore`. This module imports
only `SlabCore` and `Checker` (for `Interval`, `Verdict`, the certificate checkers and
`checkUnitInterval`) and never refers to the meat or dairy types.

* Each cold-pressed grain-bar ingredient has COA intervals for seven disjoint mass fractions
  (unsaturated fat, saturated fat, protein, available carbohydrate, soluble fiber, insoluble
  fiber, moisture), a residual (ash) interval and a sodium interval inside the ash. The seven
  coordinates form `SlabCore.SlabBox 7` with `sumLo = 1 - residual.hi`, `sumHi = 1 - residual.lo`;
  bounds come from `SlabCore.slabUpper 7` / `slabLower 7`. Because `sodium.hi ≤ residual.lo` is
  checked, every admissible lot conserves mass: `Σ c + na ≤ 1` (`cpgMassConservation`).
* Fiber-adjusted Atwater calories (21 CFR 101.9(c)(1)(i)(C)): 9 kcal/g fat, 4 kcal/g protein and
  available carbohydrate, 2 kcal/g soluble non-digestible fiber, 0 kcal/g insoluble fiber.
* `cpgRowWith`: the 20-row canonical LP (rows 0–1 weights, 2–8 house role specs, 9–19 label
  tolerances and claims).
* A 500 kg mixer batch (`CpgScaleSpec`), 0.1 kg-grid batch sheets and three verification tiers:
  generic `evaluateCpgBatch`, designated `evaluateDesignatedCpgBatch` (bound to
  `defaultCpgLimits`, `defaultCpgScale`, the canonical role order and distinct trimmed names) and
  the frozen `evaluateFrozenCpgBatchSheet` in the generated Phase 7 witness module, with the
  Phase 6 Gate 3 input validation built in from day 1.

**Trusted computing base (outside what is proved here).** Supplier COA honesty and ingredient
identity; 12-unit composite AOAC analytical variance (101.9(g)(2)); baking moisture loss (the
model is cold-pressed, yield 1); added versus intrinsic sugars, cholesterol, trans fat,
micronutrients; PDCAAS protein claims (101.9(c)(7)); allergen declarations; NIST Handbook 133
net-weight checkweighing; and real scale delivery outside the declared `± B τ j` box.

**Regulatory scope (Gate 3, P7-02, P7-03, P7-06).**
* `defaultCpgLabel` / `defaultCpgLimits` are a synthetic **enforcement-tolerance challenge**
  (21 CFR 101.9(g)(4)–(5)): a declared panel on the rounding grid that every admissible lot must
  meet within the Class I / Class II / 120% tolerances. They are not a representative commercial
  Nutrition Facts declaration: the nominal batch rounds (101.9(c), half-up) to
  `⟨40, 120, 5/2, 1/2, 7, 4, 95⟩`, not to `defaultCpgLabel`. `checkCpgRepRounding` is the separate
  representative-rounding check; reasonable deviations under 101.9(g)(6) (cGMP) are not modeled.
* The claim rows (High Fiber `≥ 5.6 g`, disclosure-free fat `≤ 3 g`, Low Sodium `≤ 140 mg`) are
  modeled only for the 40 g grain-bar RACC (101.12 Table 2). For a small RACC (`servingG ≤ 30`)
  the per-50 g side clauses of 101.61(b)(4) and 101.62(b)(2) are **not** implemented.
* `solFiber` / `insolFiber` are compositional fractions. They do not establish that the fiber is
  FDA "dietary fiber" with a physiological effect (101.9(c)(6)(i); FDA's dietary-fiber Q&A and
  its enforcement discretion for inulin-type fructans and mixed plant cell-wall fibers).
* The Atwater vector `[9, 9, 4, 4, 2, 0, 0]` assumes a clean split between digestible
  carbohydrate and soluble / insoluble fiber and excludes sugar alcohols (101.9(c)(1)(i)(C)).
* Protein is Class II on the assumption that it is indigenous (101.9(g)(3)–(4)); the 101.9(c)(7)
  PDCAAS `< 20%` "not a significant source of protein" trigger is outside the model.
* `cpgCompliant_disclosure_clear` covers total fat, saturated fat and sodium only; cholesterol
  (`≤ 60 mg`, 101.13(h)(1)) is outside the model.
* Identifiers: `cpgTrimName` trims only ASCII `Char.isWhitespace` (space, tab, CR, LF) so that it
  reduces in the kernel. Full Unicode hygiene (control / format characters, invisible names,
  NFC duplicates) is enforced at CSV ingestion in `python/solve_and_emit.py`, not here.

Names carry a `cpg` / `Cpg` / `g` prefix so the module coexists with the meat and dairy names.
-/

namespace RobustFormulation

/-! ## Domain types -/

inductive CpgRole where
  | grainBase
  | solubleFiber
  | insolubleFiber
  | cocoaFlavor
  | nutSeed
  | binderSyrup
  | salt
  deriving Repr, DecidableEq, BEq

structure CpgIngredient where
  name : String
  role : CpgRole
  unsatFat : Interval
  satFat : Interval
  protein : Interval
  availCarb : Interval
  solFiber : Interval
  insolFiber : Interval
  moisture : Interval
  residual : Interval
  sodium : Interval
  costPerKg : Rat
  deriving Repr, DecidableEq

/-- A lot's seven disjoint mass fractions (residual ash and sodium are tracked separately). -/
structure CpgComp where
  unsatFat : Rat
  satFat : Rat
  protein : Rat
  availCarb : Rat
  solFiber : Rat
  insolFiber : Rat
  moisture : Rat
  deriving Repr, DecidableEq

/-- Declared Nutrition Facts panel: serving size (g) and per-serving declarations (g, kcal, mg). -/
structure CpgLabel where
  servingG : Rat
  declCalories : Rat
  declTotalFat : Rat
  declSatFat : Rat
  declFiber : Rat
  declProtein : Rat
  declSodiumMg : Rat
  deriving Repr, DecidableEq

/-- One 40 g bar (RACC, 21 CFR 101.12 Table 2): 120 kcal, 2.5 g fat, 1 g sat fat, 6 g fiber,
    4 g protein, 120 mg sodium. A synthetic enforcement-tolerance challenge (101.9(g)(4)–(5)),
    not a representative Nutrition Facts declaration (see `checkCpgRepRounding`). -/
def defaultCpgLabel : CpgLabel := ⟨40, 120, 5/2, 1, 6, 4, 120⟩

structure CpgLimits where
  label : CpgLabel
  minGrainBase : Rat
  maxInsolFiberAdded : Rat
  minCocoa : Rat
  minNutSeed : Rat
  minBinderSyrup : Rat
  minSalt : Rat
  maxSalt : Rat
  minMoisture : Rat
  maxMoisture : Rat
  maxFatClaimG : Rat
  minHighFiberG : Rat
  maxLowSodiumMg : Rat
  deriving Repr, DecidableEq

/-- Modeled baseline limits.

    **Statutory (21 CFR):** the declared panel must sit on the 101.9(c) rounding grid; Class I
    fiber `≥ 100%` of declared (101.9(g)(4)(i)); Class II protein `≥ 80%` of declared
    (101.9(g)(4)(ii)); calories, total fat, saturated fat and sodium `≤ 120%` of declared
    (101.9(g)(5)); "High Fiber" `≥ 5.6 g` per 40 g RACC (101.54(b), `minHighFiberG`);
    disclosure-free fat `≤ 3 g` per RACC (101.54(d)(1) with 101.62(b)(2), `maxFatClaimG`);
    "Low Sodium" `≤ 140 mg` per RACC (101.61(b)(4), `maxLowSodiumMg`). The 101.13(h)(1)
    disclosure ceilings follow (`cpgCompliant_disclosure_clear`).

    **House specifications (not CFR):** grain base `≥ 40%`, added insoluble fiber `≤ 8%`, cocoa
    `≥ 5%`, nut/seed `≥ 2%`, binder syrup `≥ 22%`, salt in `[0.5%, 0.7%]`, moisture in
    `[7%, 16%]`.

    **Scope:** claim thresholds are for the 40 g grain-bar RACC only (no small-RACC per-50 g
    clauses); fiber rows are compositional, not dietary-fiber eligibility; protein is Class II
    without PDCAAS. **Excluded (outside the trusted base):** see the module header. -/
def defaultCpgLimits : CpgLimits :=
  { label := defaultCpgLabel, minGrainBase := 2/5, maxInsolFiberAdded := 2/25, minCocoa := 1/20,
    minNutSeed := 1/50, minBinderSyrup := 11/50, minSalt := 1/200, maxSalt := 7/1000,
    minMoisture := 7/100, maxMoisture := 4/25, maxFatClaimG := 3, minHighFiberG := 28/5,
    maxLowSodiumMg := 140 }

abbrev CpgBlend := List (CpgIngredient × Rat)

/-! ## The macronutrient slab `SlabBox 7` -/

def CpgIngredient.loVec (s : CpgIngredient) : Nat → Rat
  | 0 => s.unsatFat.lo
  | 1 => s.satFat.lo
  | 2 => s.protein.lo
  | 3 => s.availCarb.lo
  | 4 => s.solFiber.lo
  | 5 => s.insolFiber.lo
  | 6 => s.moisture.lo
  | _ => 0

def CpgIngredient.hiVec (s : CpgIngredient) : Nat → Rat
  | 0 => s.unsatFat.hi
  | 1 => s.satFat.hi
  | 2 => s.protein.hi
  | 3 => s.availCarb.hi
  | 4 => s.solFiber.hi
  | 5 => s.insolFiber.hi
  | 6 => s.moisture.hi
  | _ => 0

/-- Seven COA intervals with `1 - residual.hi ≤ Σ ≤ 1 - residual.lo`. -/
def CpgIngredient.toSlabBox (s : CpgIngredient) : SlabBox 7 :=
  ⟨s.loVec, s.hiVec, 1 - s.residual.hi, 1 - s.residual.lo⟩

def CpgComp.toVec (c : CpgComp) : Nat → Rat
  | 0 => c.unsatFat
  | 1 => c.satFat
  | 2 => c.protein
  | 3 => c.availCarb
  | 4 => c.solFiber
  | 5 => c.insolFiber
  | 6 => c.moisture
  | _ => 0

def cpgSum (c : CpgComp) : Rat :=
  c.unsatFat + c.satFat + c.protein + c.availCarb + c.solFiber + c.insolFiber + c.moisture

def CpgComp.InCpgBox (c : CpgComp) (s : CpgIngredient) : Prop :=
  inInterval c.unsatFat s.unsatFat ∧ inInterval c.satFat s.satFat ∧
  inInterval c.protein s.protein ∧ inInterval c.availCarb s.availCarb ∧
  inInterval c.solFiber s.solFiber ∧ inInterval c.insolFiber s.insolFiber ∧
  inInterval c.moisture s.moisture

/-- Inside the COA box with the residual closing the mass: `residual.lo ≤ 1 - Σ c ≤ residual.hi`. -/
def CpgComp.InCpgSlab (c : CpgComp) (s : CpgIngredient) : Prop :=
  c.InCpgBox s ∧ 1 - s.residual.hi ≤ cpgSum c ∧ cpgSum c ≤ 1 - s.residual.lo

instance (c : CpgComp) (s : CpgIngredient) : Decidable (c.InCpgSlab s) := by
  unfold CpgComp.InCpgSlab CpgComp.InCpgBox inInterval; infer_instance

theorem vsum_seven (f : Nat → Rat) : vsum 7 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [vsum]; grind

theorem CpgComp.vec_bounds {c : CpgComp} {s : CpgIngredient} (h : c.InCpgBox s) :
    ∀ i < 7, s.toSlabBox.lo i ≤ c.toVec i ∧ c.toVec i ≤ s.toSlabBox.hi i := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  intro i hi
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | n + 7, h => exact absurd h (by omega)

theorem CpgComp.inSlab_of {c : CpgComp} {s : CpgIngredient} (h : c.InCpgSlab s) :
    s.toSlabBox.InSlab c.toVec := by
  refine ⟨CpgComp.vec_bounds h.1, ?_, ?_⟩ <;>
    simp only [CpgIngredient.toSlabBox, vsum_seven, CpgComp.toVec] <;>
    grind [h.2.1, h.2.2, cpgSum]

/-- A linear functional on the seven coordinates. -/
structure CpgLinCoeff where
  unsatFat : Rat
  satFat : Rat
  protein : Rat
  availCarb : Rat
  solFiber : Rat
  insolFiber : Rat
  moisture : Rat
  deriving Repr

def CpgLinCoeff.eval (k : CpgLinCoeff) (c : CpgComp) : Rat :=
  k.unsatFat * c.unsatFat + k.satFat * c.satFat + k.protein * c.protein +
  k.availCarb * c.availCarb + k.solFiber * c.solFiber + k.insolFiber * c.insolFiber +
  k.moisture * c.moisture

def CpgLinCoeff.toVec (k : CpgLinCoeff) : Nat → Rat
  | 0 => k.unsatFat
  | 1 => k.satFat
  | 2 => k.protein
  | 3 => k.availCarb
  | 4 => k.solFiber
  | 5 => k.insolFiber
  | 6 => k.moisture
  | _ => 0

theorem CpgLinCoeff.eval_eq_vsum (k : CpgLinCoeff) (c : CpgComp) :
    k.eval c = vsum 7 (fun i => k.toVec i * c.toVec i) := by
  rw [vsum_seven]; simp only [CpgLinCoeff.eval, CpgLinCoeff.toVec, CpgComp.toVec]

/-- Exact slab upper bound (`SlabCore.slabUpper 7`). -/
def CpgLinCoeff.gSlabUpper (k : CpgLinCoeff) (s : CpgIngredient) : Rat :=
  slabUpper 7 k.toVec s.toSlabBox

def CpgLinCoeff.gSlabLower (k : CpgLinCoeff) (s : CpgIngredient) : Rat :=
  slabLower 7 k.toVec s.toSlabBox

/-- Independent-box upper bound (ignores the residual closure). -/
def CpgLinCoeff.gBoxUpper (k : CpgLinCoeff) (s : CpgIngredient) : Rat :=
  boxUpper 7 k.toVec s.toSlabBox

def CpgLinCoeff.gBoxLower (k : CpgLinCoeff) (s : CpgIngredient) : Rat :=
  -boxUpper 7 (fun i => -k.toVec i) s.toSlabBox

theorem gEval_le_slabUpper (k : CpgLinCoeff) {c : CpgComp} {s : CpgIngredient}
    (h : c.InCpgSlab s) : k.eval c ≤ k.gSlabUpper s := by
  rw [k.eval_eq_vsum]; exact eval_le_slabUpper _ (CpgComp.inSlab_of h)

theorem gSlabLower_le_eval (k : CpgLinCoeff) {c : CpgComp} {s : CpgIngredient}
    (h : c.InCpgSlab s) : k.gSlabLower s ≤ k.eval c := by
  rw [k.eval_eq_vsum]; exact slabLower_le_eval _ (CpgComp.inSlab_of h)

theorem cpgBoxUpper_bound (n : Nat) (k : Nat → Rat) (s : SlabBox n) (c : Nat → Rat)
    (h : ∀ i < n, s.lo i ≤ c i ∧ c i ≤ s.hi i) : vsum n (fun i => k i * c i) ≤ boxUpper n k s :=
  vsum_le (fun i hi => mul_le_ite_upper (h i hi).1 (h i hi).2)

theorem gEval_le_boxUpper (k : CpgLinCoeff) {c : CpgComp} {s : CpgIngredient}
    (h : c.InCpgBox s) : k.eval c ≤ k.gBoxUpper s := by
  rw [k.eval_eq_vsum]; exact cpgBoxUpper_bound 7 _ _ _ (CpgComp.vec_bounds h)

theorem gBoxLower_le_eval (k : CpgLinCoeff) {c : CpgComp} {s : CpgIngredient}
    (h : c.InCpgBox s) : k.gBoxLower s ≤ k.eval c := by
  have h1 := cpgBoxUpper_bound 7 (fun i => -k.toVec i) s.toSlabBox c.toVec (CpgComp.vec_bounds h)
  have e : vsum 7 (fun i => -k.toVec i * c.toVec i) = -vsum 7 (fun i => k.toVec i * c.toVec i) := by
    rw [← vsum_neg]; exact vsum_congr (fun i _ => by grind)
  rw [e] at h1
  simp only [CpgLinCoeff.gBoxLower]; rw [k.eval_eq_vsum]; grind

/-- Total fat `unsatFat + satFat` (g per g). -/
def cpgTotalFatK : CpgLinCoeff := ⟨1, 1, 0, 0, 0, 0, 0⟩
def cpgSatFatK : CpgLinCoeff := ⟨0, 1, 0, 0, 0, 0, 0⟩
def cpgProteinK : CpgLinCoeff := ⟨0, 0, 1, 0, 0, 0, 0⟩
/-- Dietary fiber, soluble + insoluble. -/
def cpgFiberK : CpgLinCoeff := ⟨0, 0, 0, 0, 1, 1, 0⟩
def cpgMoistureK : CpgLinCoeff := ⟨0, 0, 0, 0, 0, 0, 1⟩
/-- Fiber-adjusted Atwater calories (kcal per g), 21 CFR 101.9(c)(1)(i)(C). -/
def cpgKcalK : CpgLinCoeff := ⟨9, 9, 4, 4, 2, 0, 0⟩

/-! ## Blend sums and realizations -/

def gLinSum (g : CpgIngredient → Rat) : CpgBlend → Rat
  | [] => 0
  | (s, x) :: ls => x * g s + gLinSum g ls

def cpgRoleInd (r : CpgRole) (s : CpgIngredient) : Rat := if s.role = r then 1 else 0

def cpgWeightSum (b : CpgBlend) : Rat := gLinSum (fun _ => 1) b

def cpgRoleSum (r : CpgRole) (b : CpgBlend) : Rat := gLinSum (cpgRoleInd r) b

def CpgWeightsNonneg (b : CpgBlend) : Prop := ∀ l ∈ b, 0 ≤ l.2

def gRealSum (k : CpgLinCoeff) : CpgBlend → List CpgComp → Rat
  | (_, x) :: ls, c :: cs => x * k.eval c + gRealSum k ls cs
  | _, _ => 0

/-- Blend sodium (g per g) for per-lot sodium fractions `na`. -/
def gNaSum : CpgBlend → List Rat → Rat
  | (_, x) :: ls, n :: ns => x * n + gNaSum ls ns
  | _, _ => 0

/-- Lot-by-lot realization under a per-ingredient predicate. -/
def CpgRealizesWith (P : CpgComp → CpgIngredient → Prop) : CpgBlend → List CpgComp → Prop
  | [], [] => True
  | l :: ls, c :: cs => P c l.1 ∧ CpgRealizesWith P ls cs
  | _, _ => False

/-- Every lot is inside its COA box with the residual closing the mass. -/
def RealizesCpg (b : CpgBlend) (r : List CpgComp) : Prop := CpgRealizesWith CpgComp.InCpgSlab b r

/-- Every lot is inside its COA box (residual closure ignored). -/
def RealizesCpgBox (b : CpgBlend) (r : List CpgComp) : Prop := CpgRealizesWith CpgComp.InCpgBox b r

/-- Every lot's sodium fraction lies in its COA sodium interval. -/
def RealizesNa : CpgBlend → List Rat → Prop
  | [], [] => True
  | l :: ls, n :: ns => inInterval n l.1.sodium ∧ RealizesNa ls ns
  | _, _ => False

theorem gLinSum_neg (g : CpgIngredient → Rat) (b : CpgBlend) :
    gLinSum (fun s => -g s) b = -gLinSum g b := by
  induction b with
  | nil => simp only [gLinSum]; grind
  | cons l ls ih => obtain ⟨s, x⟩ := l; simp only [gLinSum]; rw [ih]; grind

theorem cpgWeights_cons {s : CpgIngredient} {x : Rat} {ls : CpgBlend}
    (hw : CpgWeightsNonneg ((s, x) :: ls)) : 0 ≤ x ∧ CpgWeightsNonneg ls :=
  ⟨hw (s, x) (by simp), fun l hl => hw l (by simp [hl])⟩

theorem gLinSum_nonneg {g : CpgIngredient → Rat} (hg : ∀ s, 0 ≤ g s) :
    ∀ (b : CpgBlend), CpgWeightsNonneg b → 0 ≤ gLinSum g b
  | [], _ => by simp only [gLinSum]; grind
  | (s, x) :: ls, hw => by
      obtain ⟨hx, hls⟩ := cpgWeights_cons hw
      have ih := gLinSum_nonneg hg ls hls
      have := Rat.mul_nonneg hx (hg s)
      simp only [gLinSum]; grind

theorem gRealSum_le_gLinSum {P : CpgComp → CpgIngredient → Prop} {k : CpgLinCoeff}
    {U : CpgIngredient → Rat} (hU : ∀ s c, P c s → k.eval c ≤ U s) :
    ∀ (b : CpgBlend) (r : List CpgComp), CpgWeightsNonneg b → CpgRealizesWith P b r →
      gRealSum k b r ≤ gLinSum U b
  | [], [], _, _ => by simp only [gRealSum, gLinSum]; grind
  | [], _ :: _, _, hr => by simp [CpgRealizesWith] at hr
  | _ :: _, [], _, hr => by simp [CpgRealizesWith] at hr
  | (s, x) :: ls, c :: cs, hw, hr => by
      obtain ⟨hx, hls⟩ := cpgWeights_cons hw
      have ih := gRealSum_le_gLinSum hU ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left (hU s c hr.1) hx
      simp only [gRealSum, gLinSum]; grind

theorem gLinSum_le_gRealSum {P : CpgComp → CpgIngredient → Prop} {k : CpgLinCoeff}
    {L : CpgIngredient → Rat} (hL : ∀ s c, P c s → L s ≤ k.eval c) :
    ∀ (b : CpgBlend) (r : List CpgComp), CpgWeightsNonneg b → CpgRealizesWith P b r →
      gLinSum L b ≤ gRealSum k b r
  | [], [], _, _ => by simp only [gRealSum, gLinSum]; grind
  | [], _ :: _, _, hr => by simp [CpgRealizesWith] at hr
  | _ :: _, [], _, hr => by simp [CpgRealizesWith] at hr
  | (s, x) :: ls, c :: cs, hw, hr => by
      obtain ⟨hx, hls⟩ := cpgWeights_cons hw
      have ih := gLinSum_le_gRealSum hL ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left (hL s c hr.1) hx
      simp only [gRealSum, gLinSum]; grind

theorem gNaSum_le :
    ∀ (b : CpgBlend) (na : List Rat), CpgWeightsNonneg b → RealizesNa b na →
      gNaSum b na ≤ gLinSum (fun s => s.sodium.hi) b
  | [], [], _, _ => by simp only [gNaSum, gLinSum]; grind
  | [], _ :: _, _, hr => by simp [RealizesNa] at hr
  | _ :: _, [], _, hr => by simp [RealizesNa] at hr
  | (s, x) :: ls, n :: ns, hw, hr => by
      obtain ⟨hx, hls⟩ := cpgWeights_cons hw
      have ih := gNaSum_le ls ns hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left hr.1.2 hx
      simp only [gNaSum, gLinSum]; grind

/-! ## Compliance -/

/-- Label compliance of blend `b` realized by lots `r` with sodium fractions `na` (per g of bar,
    cold-pressed, yield 1). Rows: house role specs; 120% caps on calories, total fat, saturated
    fat and sodium (101.9(g)(5)); disclosure-free fat (101.54(d)(1)); Class I fiber and High
    Fiber (101.9(g)(4)(i), 101.54(b)); Class II protein (101.9(g)(4)(ii)); Low Sodium
    (101.61(b)(4)); moisture band. -/
def CpgCompliant (lim : CpgLimits) (b : CpgBlend) (r : List CpgComp) (na : List Rat) : Prop :=
  CpgWeightsNonneg b ∧ cpgWeightSum b = 1 ∧ RealizesNa b na ∧
  lim.minGrainBase ≤ cpgRoleSum .grainBase b ∧
  cpgRoleSum .insolubleFiber b ≤ lim.maxInsolFiberAdded ∧
  lim.minCocoa ≤ cpgRoleSum .cocoaFlavor b ∧ lim.minNutSeed ≤ cpgRoleSum .nutSeed b ∧
  lim.minBinderSyrup ≤ cpgRoleSum .binderSyrup b ∧
  lim.minSalt ≤ cpgRoleSum .salt b ∧ cpgRoleSum .salt b ≤ lim.maxSalt ∧
  gRealSum cpgKcalK b r ≤ 6/5 * lim.label.declCalories / lim.label.servingG ∧
  gRealSum cpgTotalFatK b r ≤ 6/5 * lim.label.declTotalFat / lim.label.servingG ∧
  gRealSum cpgTotalFatK b r ≤ lim.maxFatClaimG / lim.label.servingG ∧
  gRealSum cpgSatFatK b r ≤ 6/5 * lim.label.declSatFat / lim.label.servingG ∧
  lim.label.declFiber / lim.label.servingG ≤ gRealSum cpgFiberK b r ∧
  lim.minHighFiberG / lim.label.servingG ≤ gRealSum cpgFiberK b r ∧
  4/5 * lim.label.declProtein / lim.label.servingG ≤ gRealSum cpgProteinK b r ∧
  gNaSum b na ≤ 6/5 * lim.label.declSodiumMg / (1000 * lim.label.servingG) ∧
  gNaSum b na ≤ lim.maxLowSodiumMg / (1000 * lim.label.servingG) ∧
  lim.minMoisture ≤ gRealSum cpgMoistureK b r ∧ gRealSum cpgMoistureK b r ≤ lim.maxMoisture

/-- Compliance for every residual-closed realization in the COA boxes and every admissible
    sodium content. -/
def CpgSlabCompliant (lim : CpgLimits) (b : CpgBlend) : Prop :=
  ∀ r na, RealizesCpg b r → RealizesNa b na → CpgCompliant lim b r na

/-- Compliance for every realization in the COA boxes, residual closure ignored. -/
def CpgBoxCompliant (lim : CpgLimits) (b : CpgBlend) : Prop :=
  ∀ r na, RealizesCpgBox b r → RealizesNa b na → CpgCompliant lim b r na

/-- **Disclosure implication (21 CFR 101.13(h)(1)).** Under `defaultCpgLimits`, any compliant
    40 g bar carries at most 13 g total fat, 4 g saturated fat and 480 mg sodium, so no
    disclosure statement is triggered for these three nutrients. Cholesterol (`≤ 60 mg`) is
    outside the model and is not verified. -/
theorem cpgCompliant_disclosure_clear {b : CpgBlend} {r : List CpgComp} {na : List Rat}
    (h : CpgCompliant defaultCpgLimits b r na) :
    40 * gRealSum cpgTotalFatK b r ≤ 13 ∧ 40 * gRealSum cpgSatFatK b r ≤ 4 ∧
    40 * 1000 * gNaSum b na ≤ 480 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hf, hs, -, -, -, -, hn, -, -⟩ := h
  have ef : defaultCpgLimits.maxFatClaimG / defaultCpgLimits.label.servingG = 3/40 := by
    decide +kernel
  have es : 6/5 * defaultCpgLimits.label.declSatFat / defaultCpgLimits.label.servingG = 3/100 := by
    decide +kernel
  have en : defaultCpgLimits.maxLowSodiumMg / (1000 * defaultCpgLimits.label.servingG) =
      7/2000 := by decide +kernel
  rw [ef] at hf; rw [es] at hs; rw [en] at hn
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## The 20 canonical rows -/

def cpgM : Nat := 20

/-- Row `i`: coefficient per ingredient and right-hand side, `rhs ≤ ∑ x_j a_j`. `U` / `L` are
    the per-ingredient upper / lower bounds of a linear functional (slab or box); sodium rows use
    the COA sodium ceiling in both models. -/
def cpgRowWith (U L : CpgLinCoeff → CpgIngredient → Rat) (lim : CpgLimits) :
    Nat → (CpgIngredient → Rat) × Rat
  | 0 => (fun _ => 1, 1)
  | 1 => (fun _ => -1, -1)
  | 2 => (fun s => cpgRoleInd .grainBase s, lim.minGrainBase)
  | 3 => (fun s => -cpgRoleInd .insolubleFiber s, -lim.maxInsolFiberAdded)
  | 4 => (fun s => cpgRoleInd .cocoaFlavor s, lim.minCocoa)
  | 5 => (fun s => cpgRoleInd .nutSeed s, lim.minNutSeed)
  | 6 => (fun s => cpgRoleInd .binderSyrup s, lim.minBinderSyrup)
  | 7 => (fun s => cpgRoleInd .salt s, lim.minSalt)
  | 8 => (fun s => -cpgRoleInd .salt s, -lim.maxSalt)
  | 9 => (fun s => -U cpgKcalK s, -(6/5 * lim.label.declCalories / lim.label.servingG))
  | 10 => (fun s => -U cpgTotalFatK s, -(6/5 * lim.label.declTotalFat / lim.label.servingG))
  | 11 => (fun s => -U cpgTotalFatK s, -(lim.maxFatClaimG / lim.label.servingG))
  | 12 => (fun s => -U cpgSatFatK s, -(6/5 * lim.label.declSatFat / lim.label.servingG))
  | 13 => (fun s => L cpgFiberK s, lim.label.declFiber / lim.label.servingG)
  | 14 => (fun s => L cpgFiberK s, lim.minHighFiberG / lim.label.servingG)
  | 15 => (fun s => L cpgProteinK s, 4/5 * lim.label.declProtein / lim.label.servingG)
  | 16 => (fun s => -s.sodium.hi,
            -(6/5 * lim.label.declSodiumMg / (1000 * lim.label.servingG)))
  | 17 => (fun s => -s.sodium.hi, -(lim.maxLowSodiumMg / (1000 * lim.label.servingG)))
  | 18 => (fun s => L cpgMoistureK s, lim.minMoisture)
  | 19 => (fun s => -U cpgMoistureK s, -lim.maxMoisture)
  | _ => (fun _ => 0, 0)

/-- Slab rows. -/
def cpgRow (lim : CpgLimits) : Nat → (CpgIngredient → Rat) × Rat :=
  cpgRowWith CpgLinCoeff.gSlabUpper CpgLinCoeff.gSlabLower lim

/-- Independent-box rows. -/
def cpgBoxRow (lim : CpgLimits) : Nat → (CpgIngredient → Rat) × Rat :=
  cpgRowWith CpgLinCoeff.gBoxUpper CpgLinCoeff.gBoxLower lim

def CpgRowsHoldWith (row : Nat → (CpgIngredient → Rat) × Rat) (b : CpgBlend) : Prop :=
  ∀ i < cpgM, (row i).2 ≤ gLinSum (row i).1 b

/-- Endpoint conditions: non-negative weights and every row. -/
def CpgEndpointsWith (row : Nat → (CpgIngredient → Rat) × Rat) (b : CpgBlend) : Prop :=
  CpgWeightsNonneg b ∧ CpgRowsHoldWith row b

def CpgSlabEndpoints (lim : CpgLimits) (b : CpgBlend) : Prop :=
  CpgEndpointsWith (cpgRow lim) b

def CpgBoxEndpoints (lim : CpgLimits) (b : CpgBlend) : Prop :=
  CpgEndpointsWith (cpgBoxRow lim) b

theorem cpgCompliant_of_rows {U L : CpgLinCoeff → CpgIngredient → Rat} {lim : CpgLimits}
    {b : CpgBlend} {r : List CpgComp} {na : List Rat} (hw : CpgWeightsNonneg b)
    (hna : RealizesNa b na) (hN : gNaSum b na ≤ gLinSum (fun s => s.sodium.hi) b)
    (hU : ∀ k, gRealSum k b r ≤ gLinSum (U k) b) (hL : ∀ k, gLinSum (L k) b ≤ gRealSum k b r)
    (h : CpgRowsHoldWith (cpgRowWith U L lim) b) : CpgCompliant lim b r na := by
  have r0 := h 0 (by decide); have r1 := h 1 (by decide); have r2 := h 2 (by decide)
  have r3 := h 3 (by decide); have r4 := h 4 (by decide); have r5 := h 5 (by decide)
  have r6 := h 6 (by decide); have r7 := h 7 (by decide); have r8 := h 8 (by decide)
  have r9 := h 9 (by decide); have r10 := h 10 (by decide); have r11 := h 11 (by decide)
  have r12 := h 12 (by decide); have r13 := h 13 (by decide); have r14 := h 14 (by decide)
  have r15 := h 15 (by decide); have r16 := h 16 (by decide); have r17 := h 17 (by decide)
  have r18 := h 18 (by decide); have r19 := h 19 (by decide)
  simp only [cpgRowWith, gLinSum_neg] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
  simp only [cpgRowWith, gLinSum_neg] at r10 r11 r12 r13 r14 r15 r16 r17 r18 r19
  have k1 := hU cpgKcalK; have f1 := hU cpgTotalFatK; have s1 := hU cpgSatFatK
  have b1 := hL cpgFiberK; have p1 := hL cpgProteinK
  have m1 := hL cpgMoistureK; have m2 := hU cpgMoistureK
  unfold CpgCompliant cpgWeightSum cpgRoleSum
  refine ⟨hw, ?_, hna, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    grind

/-- **Slab robustness:** the endpoint conditions imply compliance for every residual-closed
    realization of every lot in its COA box and every admissible sodium content. -/
theorem cpgSlabRobust {lim : CpgLimits} {b : CpgBlend} (h : CpgSlabEndpoints lim b) :
    CpgSlabCompliant lim b := fun r na hr hn =>
  cpgCompliant_of_rows h.1 hn (gNaSum_le b na h.1 hn)
    (fun k => gRealSum_le_gLinSum (fun _ _ hc => gEval_le_slabUpper k hc) b r h.1 hr)
    (fun k => gLinSum_le_gRealSum (fun _ _ hc => gSlabLower_le_eval k hc) b r h.1 hr) h.2

/-- **Independent-box robustness** (comparison model). -/
theorem cpgBoxRobust {lim : CpgLimits} {b : CpgBlend} (h : CpgBoxEndpoints lim b) :
    CpgBoxCompliant lim b := fun r na hr hn =>
  cpgCompliant_of_rows h.1 hn (gNaSum_le b na h.1 hn)
    (fun k => gRealSum_le_gLinSum (fun _ _ hc => gEval_le_boxUpper k hc) b r h.1 hr)
    (fun k => gLinSum_le_gRealSum (fun _ _ hc => gBoxLower_le_eval k hc) b r h.1 hr) h.2

/-! ## Day-1 input validation and the 21 CFR 101.9(c) rounding grid -/

/-- `q` is an exact non-negative integer multiple of `step`. -/
def isExactGridStep (q step : Rat) : Bool :=
  let r := q / step
  r.den == 1 && decide (0 ≤ r.num)

/-- Calories (101.9(c)(1)): 0, 5–50 kcal in 5 kcal steps, above 50 kcal in 10 kcal steps. -/
def cpgCaloriesOnGrid (v : Rat) : Bool :=
  decide (v = 0) || (decide (5 ≤ v) && decide (v ≤ 50) && isExactGridStep v 5) ||
  (decide (50 < v) && isExactGridStep v 10)

/-- Fat grams (101.9(c)(2)): 0, 0.5–5 g in 0.5 g steps, above 5 g in 1 g steps. -/
def cpgFatOnGrid (v : Rat) : Bool :=
  decide (v = 0) || (decide (1/2 ≤ v) && decide (v ≤ 5) && isExactGridStep v (1/2)) ||
  (decide (5 < v) && isExactGridStep v 1)

/-- Fiber and protein grams (101.9(c)(6)–(7)): 0 or whole grams from 1 g. -/
def cpgGramOnGrid (v : Rat) : Bool :=
  decide (v = 0) || (decide (1 ≤ v) && isExactGridStep v 1)

/-- Sodium mg (101.9(c)(4)): 0, 5–140 mg in 5 mg steps, above 140 mg in 10 mg steps. -/
def cpgSodiumOnGrid (v : Rat) : Bool :=
  decide (v = 0) || (decide (5 ≤ v) && decide (v ≤ 140) && isExactGridStep v 5) ||
  (decide (140 < v) && isExactGridStep v 10)

/-- A declared panel on the 21 CFR 101.9(c) rounding grid with `declSatFat ≤ declTotalFat`. -/
def checkCpgLabelValid (lbl : CpgLabel) : Bool :=
  decide (0 < lbl.servingG) && cpgCaloriesOnGrid lbl.declCalories &&
  cpgFatOnGrid lbl.declTotalFat && cpgFatOnGrid lbl.declSatFat &&
  decide (lbl.declSatFat ≤ lbl.declTotalFat) &&
  cpgGramOnGrid lbl.declFiber && cpgGramOnGrid lbl.declProtein &&
  cpgSodiumOnGrid lbl.declSodiumMg

/-- Valid label, every fraction limit in `[0, 1]`, ordered bands, non-negative claim thresholds. -/
def checkCpgLimitsValid (lim : CpgLimits) : Bool :=
  let unit (v : Rat) : Bool := decide (0 ≤ v) && decide (v ≤ 1)
  checkCpgLabelValid lim.label &&
  unit lim.minGrainBase && unit lim.maxInsolFiberAdded && unit lim.minCocoa &&
  unit lim.minNutSeed && unit lim.minBinderSyrup && unit lim.minSalt && unit lim.maxSalt &&
  unit lim.minMoisture && unit lim.maxMoisture &&
  decide (lim.minSalt ≤ lim.maxSalt) && decide (lim.minMoisture ≤ lim.maxMoisture) &&
  decide (0 ≤ lim.maxFatClaimG) && decide (0 ≤ lim.minHighFiberG) &&
  decide (0 ≤ lim.maxLowSodiumMg)

/-! ## Representative rounding (21 CFR 101.9(c), half-up) -/

/-- `lo ≤ v < hi`. -/
def cpgBand (v lo hi : Rat) : Bool := decide (lo ≤ v) && decide (v < hi)

theorem cpgBand_sound {v lo hi : Rat} (h : cpgBand v lo hi = true) : lo ≤ v ∧ v < hi := by
  simp only [cpgBand, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- Calories (101.9(c)(1)): `v` kcal rounds to the declared `d` (below 5 → 0; to 50 nearest 5;
    above 50 nearest 10; halves round up). -/
def cpgCaloriesMatchesRep (v d : Rat) : Bool :=
  cpgCaloriesOnGrid d &&
  (if d = 0 then cpgBand v 0 5
   else if d = 5 then cpgBand v 5 (15/2)
   else if d < 50 then cpgBand v (d - 5/2) (d + 5/2)
   else if d = 50 then cpgBand v (95/2) 55
   else cpgBand v (d - 5) (d + 5))

/-- Fat grams (101.9(c)(2)): below 0.5 g → 0; to 5 g nearest 0.5 g; above 5 g nearest 1 g. -/
def cpgFatMatchesRep (v d : Rat) : Bool :=
  cpgFatOnGrid d &&
  (if d = 0 then cpgBand v 0 (1/2)
   else if d = 1/2 then cpgBand v (1/2) (3/4)
   else if d < 5 then cpgBand v (d - 1/4) (d + 1/4)
   else if d = 5 then cpgBand v (19/4) (11/2)
   else cpgBand v (d - 1/2) (d + 1/2))

/-- Fiber and protein grams (101.9(c)(6)–(7)): below 0.5 g → 0; whole grams from 1 g. Values in
    `[1/2, 1)` are declared as the text "less than 1 g", which no numeric `d` matches. -/
def cpgGramMatchesRep (v d : Rat) : Bool :=
  cpgGramOnGrid d &&
  (if d = 0 then cpgBand v 0 (1/2)
   else if d = 1 then cpgBand v 1 (3/2)
   else cpgBand v (d - 1/2) (d + 1/2))

/-- Sodium mg (101.9(c)(4)): below 5 mg → 0; to 140 mg nearest 5; above 140 mg nearest 10. -/
def cpgSodiumMatchesRep (v d : Rat) : Bool :=
  cpgSodiumOnGrid d &&
  (if d = 0 then cpgBand v 0 5
   else if d = 5 then cpgBand v 5 (15/2)
   else if d < 140 then cpgBand v (d - 5/2) (d + 5/2)
   else if d = 140 then cpgBand v (275/2) 145
   else cpgBand v (d - 5) (d + 5))

/-- **Representative rounding.** The label is on the grid and each of the six declared values is
    what the realization `(b, r, na)` rounds to per serving. Separate from the enforcement rows
    (`cpgRowWith`), which check 101.9(g) tolerances against the declared panel. -/
def checkCpgRepRounding (lbl : CpgLabel) (b : CpgBlend) (r : List CpgComp) (na : List Rat) :
    Bool :=
  checkCpgLabelValid lbl &&
  cpgCaloriesMatchesRep (lbl.servingG * gRealSum cpgKcalK b r) lbl.declCalories &&
  cpgFatMatchesRep (lbl.servingG * gRealSum cpgTotalFatK b r) lbl.declTotalFat &&
  cpgFatMatchesRep (lbl.servingG * gRealSum cpgSatFatK b r) lbl.declSatFat &&
  cpgGramMatchesRep (lbl.servingG * gRealSum cpgFiberK b r) lbl.declFiber &&
  cpgGramMatchesRep (lbl.servingG * gRealSum cpgProteinK b r) lbl.declProtein &&
  cpgSodiumMatchesRep (1000 * lbl.servingG * gNaSum b na) lbl.declSodiumMg

theorem checkCpgRepRounding_sound {lbl : CpgLabel} {b : CpgBlend} {r : List CpgComp}
    {na : List Rat} (h : checkCpgRepRounding lbl b r na = true) :
    checkCpgLabelValid lbl = true ∧
    cpgCaloriesMatchesRep (lbl.servingG * gRealSum cpgKcalK b r) lbl.declCalories = true ∧
    cpgFatMatchesRep (lbl.servingG * gRealSum cpgTotalFatK b r) lbl.declTotalFat = true ∧
    cpgFatMatchesRep (lbl.servingG * gRealSum cpgSatFatK b r) lbl.declSatFat = true ∧
    cpgGramMatchesRep (lbl.servingG * gRealSum cpgFiberK b r) lbl.declFiber = true ∧
    cpgGramMatchesRep (lbl.servingG * gRealSum cpgProteinK b r) lbl.declProtein = true ∧
    cpgSodiumMatchesRep (1000 * lbl.servingG * gNaSum b na) lbl.declSodiumMg = true := by
  simp only [checkCpgRepRounding, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

theorem checkCpgRepRounding_implies_labelValid {lbl : CpgLabel} {b : CpgBlend}
    {r : List CpgComp} {na : List Rat} (h : checkCpgRepRounding lbl b r na = true) :
    checkCpgLabelValid lbl = true :=
  (checkCpgRepRounding_sound h).1

/-- Ingredient name with leading and trailing `Char.isWhitespace` (space, tab, CR, LF) removed,
    as a character list (`String.trimAscii` is kernel-stuck on byte-array strings). Intentionally
    ASCII-only: `\x0b`, `\x0c`, U+00A0 and U+200B are not trimmed here. The CSV ingestion
    (`validate_cpg_csv`) rejects Unicode control / format characters, invisible names and NFC
    duplicates before any name reaches Lean. -/
def cpgTrimName (n : String) : List Char :=
  ((n.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Non-blank trimmed name, non-negative cost, nine unit COA intervals and sodium inside the
    residual ash (`sodium.hi ≤ residual.lo`). -/
def checkCpgIngredientMeta (s : CpgIngredient) : Bool :=
  cpgTrimName s.name != [] && decide (0 ≤ s.costPerKg) &&
  checkUnitInterval s.unsatFat && checkUnitInterval s.satFat && checkUnitInterval s.protein &&
  checkUnitInterval s.availCarb && checkUnitInterval s.solFiber &&
  checkUnitInterval s.insolFiber && checkUnitInterval s.moisture &&
  checkUnitInterval s.residual && checkUnitInterval s.sodium &&
  decide (s.sodium.hi ≤ s.residual.lo)

/-- Valid metadata and a non-empty residual slab. -/
def checkCpgIngredientValid (s : CpgIngredient) : Bool :=
  checkCpgIngredientMeta s && checkSlabBoxValid s.toSlabBox

def checkCpgLineValid (l : CpgIngredient × Rat) : Bool :=
  decide (0 ≤ l.2) && checkCpgIngredientValid l.1

def cpgSameMeta (a c : CpgIngredient) : Bool :=
  a.role == c.role && decide (a.unsatFat = c.unsatFat) && decide (a.satFat = c.satFat) &&
  decide (a.protein = c.protein) && decide (a.availCarb = c.availCarb) &&
  decide (a.solFiber = c.solFiber) && decide (a.insolFiber = c.insolFiber) &&
  decide (a.moisture = c.moisture) && decide (a.residual = c.residual) &&
  decide (a.sodium = c.sodium) && decide (a.costPerKg = c.costPerKg)

/-- Lines sharing a trimmed name agree on role, all nine intervals and cost (consistent splits
    allowed); `"rolled_oats"` and `"rolled_oats "` are the same name. -/
def checkCpgDuplicatesConsistent (b : CpgBlend) : Bool :=
  b.all fun l1 => b.all fun l2 =>
    cpgTrimName l1.1.name != cpgTrimName l2.1.name || cpgSameMeta l1.1 l2.1

def checkCpgBlendValid (lim : CpgLimits) (b : CpgBlend) : Bool :=
  checkCpgLimitsValid lim && b.all checkCpgLineValid && checkCpgDuplicatesConsistent b &&
  decide (cpgWeightSum b = 1)

theorem checkCpgBlendValid_weights {lim : CpgLimits} {b : CpgBlend}
    (h : checkCpgBlendValid lim b = true) : CpgWeightsNonneg b ∧ cpgWeightSum b = 1 := by
  simp only [checkCpgBlendValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun l hl => ?_, h.2⟩
  have := h.1.1.2 l hl
  simp only [checkCpgLineValid, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

/-- **Physical mass conservation.** For a valid ingredient, every residual-closed lot and every
    admissible sodium content satisfy `Σ c + na ≤ 1` (sodium sits inside the residual ash). -/
theorem cpgMassConservation {s : CpgIngredient} {c : CpgComp} {n : Rat}
    (hv : checkCpgIngredientValid s = true) (hc : c.InCpgSlab s) (hn : inInterval n s.sodium) :
    cpgSum c + n ≤ 1 := by
  simp only [checkCpgIngredientValid, checkCpgIngredientMeta, Bool.and_eq_true,
    decide_eq_true_eq] at hv
  have hr := hv.1.2
  have := hc.2.2
  have := hn.2
  grind

def cpgCompOfVec (v : Nat → Rat) : CpgComp := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩

theorem inCpgSlab_of_inSlab {s : CpgIngredient} {v : Nat → Rat} (h : s.toSlabBox.InSlab v) :
    (cpgCompOfVec v).InCpgSlab s := by
  obtain ⟨hb, hl, hh⟩ := h
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega); have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  simp only [CpgIngredient.toSlabBox, CpgIngredient.loVec, CpgIngredient.hiVec, vsum_seven]
    at h0 h1 h2 h3 h4 h5 h6 hl hh
  exact ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, by simp only [cpgSum, cpgCompOfVec]; grind,
    by simp only [cpgSum, cpgCompOfVec]; grind⟩

/-- **Non-vacuity:** every line of a valid blend has a residual-closed realization in its COA
    box (`SlabCore.exists_inSlab`). -/
theorem checkCpgBlendValid_nonempty {lim : CpgLimits} {b : CpgBlend}
    (h : checkCpgBlendValid lim b = true) : ∀ l ∈ b, ∃ c : CpgComp, c.InCpgSlab l.1 := by
  simp only [checkCpgBlendValid, Bool.and_eq_true, List.all_eq_true] at h
  intro l hl
  have hv := h.1.1.2 l hl
  simp only [checkCpgLineValid, checkCpgIngredientValid, Bool.and_eq_true] at hv
  obtain ⟨v, hvs⟩ := exists_inSlab (checkSlabBoxValid_sound hv.2.2)
  exact ⟨cpgCompOfVec v, inCpgSlab_of_inSlab hvs⟩

/-! ## Checkers and verdicts -/

def checkCpgRowsWith (row : Nat → (CpgIngredient → Rat) × Rat) (b : CpgBlend) : Bool :=
  allLt cpgM (fun i => decide ((row i).2 ≤ gLinSum (row i).1 b))

theorem checkCpgRowsWith_sound {row : Nat → (CpgIngredient → Rat) × Rat} {b : CpgBlend}
    (h : checkCpgRowsWith row b = true) : CpgRowsHoldWith row b := by
  intro i hi
  have := allLt_sound h i hi
  simpa using this

def checkCpgSlabRobust (lim : CpgLimits) (b : CpgBlend) : Bool :=
  checkCpgBlendValid lim b && checkCpgRowsWith (cpgRow lim) b

def checkCpgBoxRobust (lim : CpgLimits) (b : CpgBlend) : Bool :=
  checkCpgBlendValid lim b && checkCpgRowsWith (cpgBoxRow lim) b

theorem checkCpgSlabRobust_endpoints {lim : CpgLimits} {b : CpgBlend}
    (h : checkCpgSlabRobust lim b = true) : CpgSlabEndpoints lim b := by
  simp only [checkCpgSlabRobust, Bool.and_eq_true] at h
  exact ⟨(checkCpgBlendValid_weights h.1).1, checkCpgRowsWith_sound h.2⟩

theorem checkCpgSlabRobust_sound {lim : CpgLimits} {b : CpgBlend}
    (h : checkCpgSlabRobust lim b = true) : CpgSlabCompliant lim b :=
  cpgSlabRobust (checkCpgSlabRobust_endpoints h)

theorem checkCpgBoxRobust_sound {lim : CpgLimits} {b : CpgBlend}
    (h : checkCpgBoxRobust lim b = true) : CpgBoxCompliant lim b := by
  simp only [checkCpgBoxRobust, Bool.and_eq_true] at h
  exact cpgBoxRobust ⟨(checkCpgBlendValid_weights h.1).1, checkCpgRowsWith_sound h.2⟩

def evaluateCpg (lim : CpgLimits) (b : CpgBlend) : Verdict :=
  if checkCpgBlendValid lim b = false then .invalid
  else if checkCpgSlabRobust lim b = true then .verified
  else .indeterminate

def evaluateCpgBox (lim : CpgLimits) (b : CpgBlend) : Verdict :=
  if checkCpgBlendValid lim b = false then .invalid
  else if checkCpgBoxRobust lim b = true then .verified
  else .indeterminate

theorem evaluateCpg_verified_sound {lim : CpgLimits} {b : CpgBlend}
    (h : evaluateCpg lim b = .verified) : CpgSlabCompliant lim b := by
  apply checkCpgSlabRobust_sound
  unfold evaluateCpg at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateCpgBox_verified_sound {lim : CpgLimits} {b : CpgBlend}
    (h : evaluateCpgBox lim b = .verified) : CpgBoxCompliant lim b := by
  apply checkCpgBoxRobust_sound
  unfold evaluateCpgBox at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateCpg_ne_infeasible (lim : CpgLimits) (b : CpgBlend) :
    evaluateCpg lim b ≠ .infeasible := by
  unfold evaluateCpg
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

/-- CPG check bound to the frozen `defaultCpgLimits` only; the blend's ingredients are the
    caller's (the frozen ingredient binding is `checkFrozenCpgBatchSheet` in the witness module). -/
def checkFrozenCpgBenchmark (b : CpgBlend) : Bool := checkCpgSlabRobust defaultCpgLimits b

/-- CPG verdict bound to the frozen `defaultCpgLimits`. -/
def evaluateFrozenCpgBenchmark (b : CpgBlend) : Verdict := evaluateCpg defaultCpgLimits b

theorem checkFrozenCpgBenchmark_sound (b : CpgBlend) :
    checkFrozenCpgBenchmark b = true → CpgSlabCompliant defaultCpgLimits b :=
  fun h => checkCpgSlabRobust_sound h

theorem evaluateFrozenCpgBenchmark_verified_sound (b : CpgBlend) :
    evaluateFrozenCpgBenchmark b = .verified → CpgSlabCompliant defaultCpgLimits b :=
  fun h => evaluateCpg_verified_sound h

/-! ## Vector form -/

def cpgBlendOf : List CpgIngredient → Vec → CpgBlend
  | [], _ => []
  | s :: ss, x => (s, x 0) :: cpgBlendOf ss (fun j => x (j + 1))

def gRowOf (g : CpgIngredient → Rat) : List CpgIngredient → Nat → Rat
  | [], _ => 0
  | s :: _, 0 => g s
  | _ :: ss, j + 1 => gRowOf g ss j

theorem cpgDot_cons (n : Nat) (u v : Vec) :
    dot (n + 1) u v = u 0 * v 0 + dot n (fun j => u (j + 1)) (fun j => v (j + 1)) := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => rw [dot, ih]; simp only [dot]; grind

theorem cpgDot_eq_vsum (n : Nat) (u v : Vec) : dot n u v = vsum n (fun j => u j * v j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, vsum]; rw [ih]

theorem gLinSum_cpgBlendOf (g : CpgIngredient → Rat) :
    ∀ (ss : List CpgIngredient) (x : Vec),
      gLinSum g (cpgBlendOf ss x) = dot ss.length (gRowOf g ss) x
  | [], _ => rfl
  | s :: ss, x => by
      rw [List.length_cons, cpgDot_cons]
      simp only [cpgBlendOf, gLinSum, gRowOf]
      rw [gLinSum_cpgBlendOf g ss]
      grind

theorem cpgWeightsNonneg_blendOf :
    ∀ (ss : List CpgIngredient) (x : Vec), (∀ j < ss.length, 0 ≤ x j) →
      CpgWeightsNonneg (cpgBlendOf ss x)
  | [], _, _ => fun l hl => by simp [cpgBlendOf] at hl
  | s :: ss, x, hx => by
      intro l hl
      simp only [cpgBlendOf, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact hx 0 (by simp)
      · exact cpgWeightsNonneg_blendOf ss _ (fun j hj => hx (j + 1) (by simp; omega)) l hl

theorem nonneg_of_cpgWeightsNonneg :
    ∀ (ss : List CpgIngredient) (x : Vec), CpgWeightsNonneg (cpgBlendOf ss x) →
      ∀ j < ss.length, 0 ≤ x j
  | [], _, _, _, hj => absurd hj (by simp)
  | s :: _, x, hw, 0, _ => hw (s, x 0) (by simp [cpgBlendOf])
  | _ :: ss, x, hw, j + 1, hj =>
      nonneg_of_cpgWeightsNonneg ss (fun j => x (j + 1))
        (fun l hl => hw l (by simp [cpgBlendOf, hl])) j (by simp at hj; omega)

/-! ## Canonical 20-row LPs and bridges -/

/-- LP data `min c·x, A x ≥ b, x ≥ 0` (a local copy, so this module needs no meat or dairy LP). -/
structure CpgLP where
  m : Nat
  n : Nat
  A : Mat
  b : Vec
  c : Vec

def buildCpgLPWith (row : Nat → (CpgIngredient → Rat) × Rat) (ss : List CpgIngredient) : CpgLP :=
  ⟨cpgM, ss.length, fun i j => gRowOf (row i).1 ss j, fun i => (row i).2,
   gRowOf (fun s => s.costPerKg) ss⟩

/-- **Canonical slab CPG LP** (20 rows). -/
def buildCpgSlabLP (lim : CpgLimits) (ss : List CpgIngredient) : CpgLP :=
  buildCpgLPWith (cpgRow lim) ss

/-- **Independent-box CPG LP** (20 rows, comparison model). -/
def buildCpgBoxLP (lim : CpgLimits) (ss : List CpgIngredient) : CpgLP :=
  buildCpgLPWith (cpgBoxRow lim) ss

def cpgLpCost (ss : List CpgIngredient) (x : Vec) : Rat :=
  dot ss.length (gRowOf (fun s => s.costPerKg) ss) x

theorem mulVec_buildCpgLPWith (row : Nat → (CpgIngredient → Rat) × Rat) (ss : List CpgIngredient)
    (x : Vec) (i : Nat) :
    mulVec (buildCpgLPWith row ss).A (buildCpgLPWith row ss).n x i =
      gLinSum (row i).1 (cpgBlendOf ss x) := by
  rw [gLinSum_cpgBlendOf]; rfl

theorem cpgLPWith_feasible_endpoints {row : Nat → (CpgIngredient → Rat) × Rat}
    {ss : List CpgIngredient} {x : Vec}
    (hx : ∀ j < (buildCpgLPWith row ss).n, 0 ≤ x j)
    (hAx : ∀ i < (buildCpgLPWith row ss).m,
      (buildCpgLPWith row ss).b i ≤ mulVec (buildCpgLPWith row ss).A (buildCpgLPWith row ss).n x i) :
    CpgEndpointsWith row (cpgBlendOf ss x) :=
  ⟨cpgWeightsNonneg_blendOf ss x hx, fun i hi => by
    have := hAx i hi; rw [mulVec_buildCpgLPWith] at this; exact this⟩

theorem cpgLPWith_of_endpoints {row : Nat → (CpgIngredient → Rat) × Rat}
    {ss : List CpgIngredient} {x : Vec} (h : CpgEndpointsWith row (cpgBlendOf ss x)) :
    (∀ j < (buildCpgLPWith row ss).n, 0 ≤ x j) ∧
    ∀ i < (buildCpgLPWith row ss).m,
      (buildCpgLPWith row ss).b i ≤ mulVec (buildCpgLPWith row ss).A (buildCpgLPWith row ss).n x i :=
  ⟨nonneg_of_cpgWeightsNonneg ss x h.1, fun i hi => by
    rw [mulVec_buildCpgLPWith]; exact h.2 i hi⟩

theorem cpgLPWith_farkas_sound {row : Nat → (CpgIngredient → Rat) × Rat} {ss : List CpgIngredient}
    {cert : FarkasCert}
    (h : checkFarkasIneq (buildCpgLPWith row ss).m (buildCpgLPWith row ss).n
      (buildCpgLPWith row ss).A (buildCpgLPWith row ss).b cert = true) :
    ∀ x : Vec, ¬ CpgEndpointsWith row (cpgBlendOf ss x) := fun x hE =>
  checkFarkasIneq_sound h ⟨x, cpgLPWith_of_endpoints hE⟩

/-- Slab LP feasibility gives the slab endpoint conditions. -/
theorem cpgSlabLP_feasible_endpoints {lim : CpgLimits} {ss : List CpgIngredient} {x : Vec}
    (hx : ∀ j < (buildCpgSlabLP lim ss).n, 0 ≤ x j)
    (hAx : ∀ i < (buildCpgSlabLP lim ss).m,
      (buildCpgSlabLP lim ss).b i ≤ mulVec (buildCpgSlabLP lim ss).A (buildCpgSlabLP lim ss).n x i) :
    CpgSlabEndpoints lim (cpgBlendOf ss x) :=
  cpgLPWith_feasible_endpoints hx hAx

/-- The slab endpoint conditions give slab LP feasibility (converse bridge). -/
theorem cpgSlabLP_of_endpoints {lim : CpgLimits} {ss : List CpgIngredient} {x : Vec}
    (h : CpgSlabEndpoints lim (cpgBlendOf ss x)) :
    (∀ j < (buildCpgSlabLP lim ss).n, 0 ≤ x j) ∧
    ∀ i < (buildCpgSlabLP lim ss).m,
      (buildCpgSlabLP lim ss).b i ≤ mulVec (buildCpgSlabLP lim ss).A (buildCpgSlabLP lim ss).n x i :=
  cpgLPWith_of_endpoints h

theorem cpgSlabLP_farkas_sound {lim : CpgLimits} {ss : List CpgIngredient} {cert : FarkasCert}
    (h : checkFarkasIneq (buildCpgSlabLP lim ss).m (buildCpgSlabLP lim ss).n
      (buildCpgSlabLP lim ss).A (buildCpgSlabLP lim ss).b cert = true) :
    ∀ x : Vec, ¬ CpgSlabEndpoints lim (cpgBlendOf ss x) :=
  cpgLPWith_farkas_sound h

theorem cpgBoxLP_farkas_sound {lim : CpgLimits} {ss : List CpgIngredient} {cert : FarkasCert}
    (h : checkFarkasIneq (buildCpgBoxLP lim ss).m (buildCpgBoxLP lim ss).n
      (buildCpgBoxLP lim ss).A (buildCpgBoxLP lim ss).b cert = true) :
    ∀ x : Vec, ¬ CpgBoxEndpoints lim (cpgBlendOf ss x) :=
  cpgLPWith_farkas_sound h

theorem cpgPrimalObj_of_check {m n : Nat} {A : Mat} {b c : Vec} {cert : PrimalDualCert}
    (h : checkPrimalDual m n A b c cert = true) :
    cert.primalObj = dot n c (Vec.ofList cert.primal) := by
  simp only [checkPrimalDual, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

def checkCpgLPOptimalWith (lim : CpgLimits) (row : Nat → (CpgIngredient → Rat) × Rat)
    (ss : List CpgIngredient) (cert : PrimalDualCert) : Bool :=
  let lp := buildCpgLPWith row ss
  checkCpgBlendValid lim (cpgBlendOf ss (Vec.ofList cert.primal)) &&
    checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkCpgLPOptimalWith_sound {lim : CpgLimits} {row : Nat → (CpgIngredient → Rat) × Rat}
    {ss : List CpgIngredient} {cert : PrimalDualCert}
    (h : checkCpgLPOptimalWith lim row ss cert = true) :
    CpgEndpointsWith row (cpgBlendOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = cpgLpCost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, CpgEndpointsWith row (cpgBlendOf ss x') →
      cpgLpCost ss (Vec.ofList cert.primal) ≤ cpgLpCost ss x' + cert.epsilon := by
  simp only [checkCpgLPOptimalWith, Bool.and_eq_true] at h
  have hs := checkPrimalDual_sound h.2
  refine ⟨cpgLPWith_feasible_endpoints hs.1 hs.2.1, cpgPrimalObj_of_check h.2, ?_⟩
  intro x' hE'
  have hf := cpgLPWith_of_endpoints hE'
  exact hs.2.2 x' hf.1 hf.2

def checkCpgSlabOptimal (lim : CpgLimits) (ss : List CpgIngredient) (cert : PrimalDualCert) :
    Bool := checkCpgLPOptimalWith lim (cpgRow lim) ss cert

def checkCpgBoxOptimal (lim : CpgLimits) (ss : List CpgIngredient) (cert : PrimalDualCert) :
    Bool := checkCpgLPOptimalWith lim (cpgBoxRow lim) ss cert

theorem checkCpgSlabOptimal_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {cert : PrimalDualCert} (h : checkCpgSlabOptimal lim ss cert = true) :
    CpgSlabCompliant lim (cpgBlendOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = cpgLpCost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, CpgSlabEndpoints lim (cpgBlendOf ss x') →
      cpgLpCost ss (Vec.ofList cert.primal) ≤ cpgLpCost ss x' + cert.epsilon :=
  have hs := checkCpgLPOptimalWith_sound h
  ⟨cpgSlabRobust hs.1, hs.2.1, hs.2.2⟩

theorem checkCpgBoxOptimal_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {cert : PrimalDualCert} (h : checkCpgBoxOptimal lim ss cert = true) :
    CpgBoxCompliant lim (cpgBlendOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = cpgLpCost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, CpgBoxEndpoints lim (cpgBlendOf ss x') →
      cpgLpCost ss (Vec.ofList cert.primal) ≤ cpgLpCost ss x' + cert.epsilon :=
  have hs := checkCpgLPOptimalWith_sound h
  ⟨cpgBoxRobust hs.1, hs.2.1, hs.2.2⟩

/-! ## Verdict with Farkas (length-guarded from day 1) -/

def evaluateCpgWithFarkas (lim : CpgLimits) (ss : List CpgIngredient) (xs : List Rat)
    (ray : FarkasCert) : Verdict :=
  if xs.length != ss.length then .invalid
  else
    match evaluateCpg lim (cpgBlendOf ss (Vec.ofList xs)) with
    | .indeterminate =>
        if checkFarkasIneq (buildCpgSlabLP lim ss).m (buildCpgSlabLP lim ss).n
            (buildCpgSlabLP lim ss).A (buildCpgSlabLP lim ss).b ray then .infeasible
        else .indeterminate
    | v => v

theorem evaluateCpgWithFarkas_length_mismatch (lim : CpgLimits) (ss : List CpgIngredient)
    (xs : List Rat) (ray : FarkasCert) (hlen : xs.length ≠ ss.length) :
    evaluateCpgWithFarkas lim ss xs ray = .invalid := by
  unfold evaluateCpgWithFarkas
  simp [hlen]

theorem evaluateCpgWithFarkas_length {lim : CpgLimits} {ss : List CpgIngredient}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateCpgWithFarkas lim ss xs ray ≠ .invalid) :
    xs.length = ss.length := by
  by_cases hl : xs.length = ss.length
  · exact hl
  · exact absurd (evaluateCpgWithFarkas_length_mismatch lim ss xs ray hl) h

theorem evaluateCpgWithFarkas_infeasible_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {xs : List Rat} {ray : FarkasCert}
    (h : evaluateCpgWithFarkas lim ss xs ray = .infeasible) :
    (∀ x : Vec, ¬ CpgSlabEndpoints lim (cpgBlendOf ss x)) ∧
    ∀ x : Vec, checkCpgSlabRobust lim (cpgBlendOf ss x) = false := by
  have hF : checkFarkasIneq (buildCpgSlabLP lim ss).m (buildCpgSlabLP lim ss).n
      (buildCpgSlabLP lim ss).A (buildCpgSlabLP lim ss).b ray = true := by
    unfold evaluateCpgWithFarkas at h
    split at h
    · cases h
    · split at h
      · split at h
        · assumption
        · cases h
      · exact absurd h (evaluateCpg_ne_infeasible lim _)
  have hno := cpgSlabLP_farkas_sound hF
  refine ⟨hno, fun x => ?_⟩
  cases hc : checkCpgSlabRobust lim (cpgBlendOf ss x) with
  | false => rfl
  | true => exact absurd (checkCpgSlabRobust_endpoints hc) (hno x)

theorem evaluateCpgWithFarkas_verified_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateCpgWithFarkas lim ss xs ray = .verified) :
    CpgSlabCompliant lim (cpgBlendOf ss (Vec.ofList xs)) := by
  apply evaluateCpg_verified_sound
  unfold evaluateCpgWithFarkas at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · assumption

/-! ## CPG Price of Robustness -/

/-- Nominal lot: seven nominal fractions and nominal sodium (the residual is `1 - Σ comp`). -/
structure CpgNom where
  comp : CpgComp
  sodium : Rat
  deriving Repr, DecidableEq

/-- Point-box ingredient at its nominal composition, residual and sodium. -/
def nominalCpgIngredient (s : CpgIngredient) (n : CpgNom) : CpgIngredient :=
  { s with unsatFat := ⟨n.comp.unsatFat, n.comp.unsatFat⟩, satFat := ⟨n.comp.satFat, n.comp.satFat⟩,
           protein := ⟨n.comp.protein, n.comp.protein⟩,
           availCarb := ⟨n.comp.availCarb, n.comp.availCarb⟩,
           solFiber := ⟨n.comp.solFiber, n.comp.solFiber⟩,
           insolFiber := ⟨n.comp.insolFiber, n.comp.insolFiber⟩,
           moisture := ⟨n.comp.moisture, n.comp.moisture⟩,
           residual := ⟨1 - cpgSum n.comp, 1 - cpgSum n.comp⟩, sodium := ⟨n.sodium, n.sodium⟩ }

def nominalCpgIngredients (ss : List CpgIngredient) (noms : List CpgNom) : List CpgIngredient :=
  List.zipWith nominalCpgIngredient ss noms

def checkInCpgSlab (c : CpgComp) (s : CpgIngredient) : Bool := decide (c.InCpgSlab s)

theorem checkInCpgSlab_sound {c : CpgComp} {s : CpgIngredient}
    (h : checkInCpgSlab c s = true) : c.InCpgSlab s := of_decide_eq_true h

/-- Every nominal lot is residual-closed inside its COA box with sodium in its interval. -/
def checkNominalCpgInSlab : List CpgIngredient → List CpgNom → Bool
  | [], [] => true
  | s :: ss, n :: ns => checkInCpgSlab n.comp s && decide (s.sodium.lo ≤ n.sodium) && decide (n.sodium ≤ s.sodium.hi) &&
      checkNominalCpgInSlab ss ns
  | _, _ => false

theorem checkNominalCpgInSlab_realizes :
    ∀ {ss : List CpgIngredient} {noms : List CpgNom}, checkNominalCpgInSlab ss noms = true →
      ∀ x : Vec, RealizesCpg (cpgBlendOf ss x) (noms.map (·.comp)) ∧
        RealizesNa (cpgBlendOf ss x) (noms.map (·.sodium))
  | [], [], _, _ => ⟨trivial, trivial⟩
  | [], _ :: _, h, _ => by simp [checkNominalCpgInSlab] at h
  | _ :: _, [], h, _ => by simp [checkNominalCpgInSlab] at h
  | s :: ss, n :: ns, h, x => by
      simp only [checkNominalCpgInSlab, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := checkNominalCpgInSlab_realizes h.2 (fun j => x (j + 1))
      exact ⟨⟨checkInCpgSlab_sound h.1.1.1, ih.1⟩, ⟨⟨h.1.1.2, h.1.2⟩, ih.2⟩⟩

/-- Slab Price of Robustness: nominals realizable, `ε = 0` on both certificates, robust optimum
    over the slab LP and nominal optimum over point-box nominal ingredients. -/
def checkCpgSlabPoR (lim : CpgLimits) (ss : List CpgIngredient) (noms : List CpgNom)
    (rob nom : PrimalDualCert) : Bool :=
  checkNominalCpgInSlab ss noms && decide (rob.epsilon = 0) && decide (nom.epsilon = 0) &&
  checkCpgSlabOptimal lim ss rob && checkCpgSlabOptimal lim (nominalCpgIngredients ss noms) nom

theorem checkCpgSlabPoR_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {noms : List CpgNom} {rob nom : PrimalDualCert}
    (h : checkCpgSlabPoR lim ss noms rob nom = true) :
    (∀ x : Vec, RealizesCpg (cpgBlendOf ss x) (noms.map (·.comp)) ∧
      RealizesNa (cpgBlendOf ss x) (noms.map (·.sodium))) ∧
    rob.epsilon = 0 ∧ nom.epsilon = 0 ∧
    CpgSlabCompliant lim (cpgBlendOf ss (Vec.ofList rob.primal)) ∧
    rob.primalObj = cpgLpCost ss (Vec.ofList rob.primal) ∧
    (∀ x' : Vec, CpgSlabEndpoints lim (cpgBlendOf ss x') →
      cpgLpCost ss (Vec.ofList rob.primal) ≤ cpgLpCost ss x') ∧
    nom.primalObj = cpgLpCost (nominalCpgIngredients ss noms) (Vec.ofList nom.primal) ∧
    (∀ x' : Vec, CpgSlabEndpoints lim (cpgBlendOf (nominalCpgIngredients ss noms) x') →
      cpgLpCost (nominalCpgIngredients ss noms) (Vec.ofList nom.primal) ≤
        cpgLpCost (nominalCpgIngredients ss noms) x') := by
  simp only [checkCpgSlabPoR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hbox, her⟩, hen⟩, hr⟩, hn⟩ := h
  have sr := checkCpgSlabOptimal_sound hr
  have sn := checkCpgSlabOptimal_sound hn
  refine ⟨checkNominalCpgInSlab_realizes hbox, her, hen, sr.1, sr.2.1, ?_, sn.2.1, ?_⟩
  · intro x' hx'; have := sr.2.2 x' hx'; rw [her] at this; grind
  · intro x' hx'; have := sn.2.2 x' hx'; rw [hen] at this; grind

/-! ## 500 kg mixer batch scale -/

/-- Batch mass (kg) and per-ingredient fractional weighing tolerances `τ j` (`± B τ j` kg). -/
structure CpgScaleSpec where
  batchMassKg : Rat
  taus : List Rat
  deriving Repr, DecidableEq

/-- 500 kg mixer batch (12,500 bars of 40 g): ±0.5 kg on the six bulk hopper bins and ±0.05 kg
    on the micro-scale `sea_salt` bin (canonical order: grain base, soluble fiber, insoluble
    fiber, cocoa, nut/seed, binder syrup, salt). -/
def defaultCpgScale : CpgScaleSpec :=
  ⟨500, [1/1000, 1/1000, 1/1000, 1/1000, 1/1000, 1/1000, 1/10000]⟩

def checkCpgScaleValid (ss : List CpgIngredient) (scale : CpgScaleSpec) : Bool :=
  decide (0 < scale.batchMassKg) && scale.taus.length == ss.length &&
  scale.taus.all (fun t => decide (0 ≤ t)) &&
  decide (vsum ss.length (Vec.ofList scale.taus) < 1)

/-- Rows 0–1 (weights sum to 1) are unshifted; rows 2–19 are shifted. -/
def cpgIsShifted (i : Nat) : Bool := !(i == 0 || i == 1)

def cpgScaleShift (lim : CpgLimits) (ss : List CpgIngredient) (taus : List Rat) (i : Nat) : Rat :=
  vsum ss.length (fun j => qabs (gRowOf (cpgRow lim i).1 ss j - (cpgRow lim i).2) *
    Vec.ofList taus j)

/-- **Weighed slab LP:** every row except 0–1 has `rhs + ∑ |a j - rhs| τ j`
    (`SlabCore.symMassBox_ratio_ge`). -/
def buildCpgScaleLP (lim : CpgLimits) (ss : List CpgIngredient) (taus : List Rat) : CpgLP :=
  ⟨cpgM, ss.length, fun i j => gRowOf (cpgRow lim i).1 ss j,
   fun i => (cpgRow lim i).2 + if cpgIsShifted i then cpgScaleShift lim ss taus i else 0,
   gRowOf (fun s => s.costPerKg) ss⟩

theorem gRowOf_const (c : Rat) : ∀ (ss : List CpgIngredient) (j : Nat), j < ss.length →
    gRowOf (fun _ => c) ss j = c
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: ss, j + 1, h => gRowOf_const c ss j (by simp at h; omega)

theorem cpg_vsum_mul_div (n : Nat) (a μ : Nat → Rat) (S : Rat) :
    vsum n (fun j => a j * (μ j / S)) = vsum n (fun j => a j * μ j) / S := by
  rw [Rat.div_def, ← vsum_const_mul_left]
  exact vsum_congr (fun j _ => by rw [Rat.div_def]; grind)

theorem gLinSum_normalized (g : CpgIngredient → Rat) (ss : List CpgIngredient) (m : Vec) :
    gLinSum g (cpgBlendOf ss (fun j => m j / vsum ss.length m)) =
      vsum ss.length (fun j => gRowOf g ss j * m j) / vsum ss.length m := by
  rw [gLinSum_cpgBlendOf, cpgDot_eq_vsum, cpg_vsum_mul_div]

theorem cpg_sum_const (c : Rat) (ss : List CpgIngredient) (m : Vec) :
    vsum ss.length (fun j => gRowOf (fun _ => c) ss j * m j) = c * vsum ss.length m := by
  rw [← vsum_smul]; exact vsum_congr (fun j hj => by rw [gRowOf_const c ss j hj])

/-- Normalized weighings meet the endpoint conditions when every shifted row holds in ratio
    form. -/
theorem cpgEndpoints_of_ratios {lim : CpgLimits} {ss : List CpgIngredient} {m : Vec}
    (hS : 0 < vsum ss.length m) (hm : ∀ j < ss.length, 0 ≤ m j)
    (h : ∀ i < cpgM, cpgIsShifted i = true →
      (cpgRow lim i).2 ≤
        vsum ss.length (fun j => gRowOf (cpgRow lim i).1 ss j * m j) / vsum ss.length m) :
    CpgSlabEndpoints lim (cpgBlendOf ss (fun j => m j / vsum ss.length m)) := by
  have hinv : 0 ≤ (vsum ss.length m)⁻¹ := by have := Rat.inv_pos.mpr hS; grind
  have hc : vsum ss.length m * (vsum ss.length m)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  refine ⟨cpgWeightsNonneg_blendOf ss _ (fun j hj => by
    rw [Rat.div_def]; exact Rat.mul_nonneg (hm j hj) hinv), fun i hi => ?_⟩
  rw [gLinSum_normalized]
  by_cases h0 : i = 0
  · subst h0; simp only [cpgRow, cpgRowWith]; rw [cpg_sum_const, Rat.div_def]; grind
  by_cases h1 : i = 1
  · subst h1; simp only [cpgRow, cpgRowWith]; rw [cpg_sum_const, Rat.div_def]; grind
  exact h i hi (by simp [cpgIsShifted, h0, h1])

/-- **Metering soundness.** A target `x` feasible for the metered LP stays compliant for every
    metered fraction vector `μ ≥ 0` with `|μ j - x j| ≤ τ j` (normalized by its total) and every
    residual-closed lot.

    Weighing domain (P5-03): `[x j - τ j, x j + τ j]` is exactly the physical metering set when
    `x j ≥ τ j` for all `j`; when `0 ≤ x j < τ j` it is conservatively sufficient. Set `τ j = 0`
    for an unused bin. LP optimality is over the shifted LP. -/
theorem cpgScaleLP_feasible_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {taus : List Rat} {x : Vec}
    (hτ : vsum ss.length (Vec.ofList taus) < 1)
    (hAx : ∀ i < cpgM, (buildCpgScaleLP lim ss taus).b i ≤
      mulVec (buildCpgScaleLP lim ss taus).A ss.length x i) :
    ∀ μ : Vec, (∀ j < ss.length, 0 ≤ μ j ∧ x j - Vec.ofList taus j ≤ μ j ∧
        μ j ≤ x j + Vec.ofList taus j) →
      CpgSlabCompliant lim (cpgBlendOf ss (fun j => μ j / vsum ss.length μ)) := by
  intro μ hμ
  have hsum : vsum ss.length x = 1 := by
    have r0 := hAx 0 (by decide)
    have r1 := hAx 1 (by decide)
    simp only [buildCpgScaleLP, mulVec, cpgDot_eq_vsum, cpgRow, cpgRowWith,
      cpgIsShifted] at r0 r1
    simp at r0 r1
    rw [cpg_sum_const] at r0 r1
    grind
  have hS : 0 < vsum ss.length μ := symMassBox_sum_pos hsum hτ (fun j hj => (hμ j hj).2.1)
  apply cpgSlabRobust
  apply cpgEndpoints_of_ratios hS (fun j hj => (hμ j hj).1)
  intro i hi hsh
  have r := hAx i hi
  simp only [buildCpgScaleLP, hsh, ↓reduceIte, mulVec, cpgDot_eq_vsum, cpgScaleShift] at r
  exact symMassBox_ratio_ge hsum hτ (fun j hj => (hμ j hj).2) r

/-- Metered optimum: valid blend, valid metering spec and an optimal certificate for the
    metered LP. Weighing domain as in `cpgScaleLP_feasible_sound`. -/
def checkCpgScaleOptimal (lim : CpgLimits) (ss : List CpgIngredient) (scale : CpgScaleSpec)
    (cert : PrimalDualCert) : Bool :=
  let lp := buildCpgScaleLP lim ss scale.taus
  checkCpgBlendValid lim (cpgBlendOf ss (Vec.ofList cert.primal)) &&
  checkCpgScaleValid ss scale && checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkCpgScaleOptimal_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {scale : CpgScaleSpec} {cert : PrimalDualCert}
    (h : checkCpgScaleOptimal lim ss scale cert = true) :
    (∀ μ : Vec, (∀ j < ss.length, 0 ≤ μ j ∧
        Vec.ofList cert.primal j - Vec.ofList scale.taus j ≤ μ j ∧
        μ j ≤ Vec.ofList cert.primal j + Vec.ofList scale.taus j) →
      CpgSlabCompliant lim (cpgBlendOf ss (fun j => μ j / vsum ss.length μ))) ∧
    cert.primalObj = cpgLpCost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, (∀ j < ss.length, 0 ≤ x' j) →
      (∀ i < cpgM, (buildCpgScaleLP lim ss scale.taus).b i ≤
        mulVec (buildCpgScaleLP lim ss scale.taus).A ss.length x' i) →
      cpgLpCost ss (Vec.ofList cert.primal) ≤ cpgLpCost ss x' + cert.epsilon := by
  simp only [checkCpgScaleOptimal, checkCpgScaleValid, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨_, ⟨⟨_, _⟩, hτ⟩⟩, hpd⟩ := h
  have hs := checkPrimalDual_sound hpd
  exact ⟨cpgScaleLP_feasible_sound hτ hs.2.1, cpgPrimalObj_of_check hpd, hs.2.2⟩

/-! ## Batch sheets (kg) -/

/-- Normalized batch fractions `M j / ∑ M`. -/
def cpgBatchBlend (ss : List CpgIngredient) (masses : List Rat) : CpgBlend :=
  cpgBlendOf ss (fun j => Vec.ofList masses j / vsum ss.length (Vec.ofList masses))

/-- Every shifted row holds at the worst metering in `[M j - B τ j, M j + B τ j]` kg. -/
def checkCpgBatchRows (lim : CpgLimits) (ss : List CpgIngredient) (scale : CpgScaleSpec)
    (masses : List Rat) : Bool :=
  allLt cpgM (fun i => !cpgIsShifted i ||
    decide (0 ≤ vsum ss.length (fun j =>
      lowerTerm (gRowOf (cpgRow lim i).1 ss j - (cpgRow lim i).2)
        (Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j)
        (Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j))))

/-- One non-negative mass per ingredient summing to the declared batch mass, a valid metering spec
    and a valid normalized blend. -/
def checkCpgBatchInputsValid (lim : CpgLimits) (ss : List CpgIngredient)
    (scale : CpgScaleSpec) (masses : List Rat) : Bool :=
  masses.length == ss.length && checkCpgScaleValid ss scale &&
  masses.all (fun m => decide (0 ≤ m)) &&
  decide (vsum ss.length (Vec.ofList masses) = scale.batchMassKg) &&
  checkCpgBlendValid lim (cpgBatchBlend ss masses)

/-- Batch check: valid inputs, positive minimum batch mass, every shifted row at the
    worst metering. Exact when `M j ≥ B τ j` for every `j`, conservatively sufficient
    otherwise (P5-03). Fractional semantics only; see `checkDesignatedCpgBatch`. -/
def checkCpgBatch (lim : CpgLimits) (ss : List CpgIngredient) (scale : CpgScaleSpec)
    (masses : List Rat) : Bool :=
  checkCpgBatchInputsValid lim ss scale masses &&
  decide (0 < vsum ss.length (fun j =>
    Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j)) &&
  checkCpgBatchRows lim ss scale masses

def evaluateCpgBatch (lim : CpgLimits) (ss : List CpgIngredient) (scale : CpgScaleSpec)
    (masses : List Rat) : Verdict :=
  if checkCpgBatchInputsValid lim ss scale masses = false then .invalid
  else if checkCpgBatch lim ss scale masses then .verified
  else .indeterminate

theorem evaluateCpgBatch_length_mismatch (lim : CpgLimits) (ss : List CpgIngredient)
    (scale : CpgScaleSpec) (masses : List Rat) (hlen : masses.length ≠ ss.length) :
    evaluateCpgBatch lim ss scale masses = .invalid := by
  unfold evaluateCpgBatch; simp [checkCpgBatchInputsValid, hlen]

/-- **Batch soundness.** A passing sheet stays compliant for every actual metering within
    `± B τ j` kg of each sheet mass and every residual-closed lot in its COA box. -/
theorem checkCpgBatch_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {scale : CpgScaleSpec} {masses : List Rat} (h : checkCpgBatch lim ss scale masses = true) :
    ∀ m : Vec, (∀ j < ss.length, 0 ≤ m j ∧
        Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j) →
      CpgSlabCompliant lim (cpgBlendOf ss (fun j => m j / vsum ss.length m)) := by
  intro m hm
  simp only [checkCpgBatch, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hpos⟩, hrows⟩ := h
  have hS : 0 < vsum ss.length m := by
    have := vsum_le (fun j hj => (hm j hj).2.1); grind
  apply cpgSlabRobust
  apply cpgEndpoints_of_ratios hS (fun j hj => (hm j hj).1)
  intro i hi hsh
  have r := allLt_sound hrows i hi
  simp only [hsh, Bool.not_true, Bool.false_or, decide_eq_true_eq] at r
  exact massBox_ratio_ge ⟨fun j hj => (hm j hj).2, hS⟩ r

theorem evaluateCpgBatch_verified_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {scale : CpgScaleSpec} {masses : List Rat}
    (h : evaluateCpgBatch lim ss scale masses = .verified) :
    checkCpgBatch lim ss scale masses = true := by
  unfold evaluateCpgBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem cpgOfList_nonneg {l : List Rat} (h : l.all (fun t => decide (0 ≤ t)) = true)
    (j : Nat) : 0 ≤ Vec.ofList l j := by
  simp only [Vec.ofList, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact Rat.le_refl
  | some v => exact h v (List.mem_of_getElem? hj)

/-- **Non-vacuity.** A passing sheet lies in its own metering box. -/
theorem checkCpgBatch_nonempty {lim : CpgLimits} {ss : List CpgIngredient}
    {scale : CpgScaleSpec} {masses : List Rat} (h : checkCpgBatch lim ss scale masses = true) :
    let m := Vec.ofList masses
    ∀ j < ss.length, 0 ≤ m j ∧ m j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
      m j ≤ m j + scale.batchMassKg * Vec.ofList scale.taus j := by
  intro m j _
  simp only [checkCpgBatch, checkCpgBatchInputsValid, checkCpgScaleValid, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, ⟨⟨⟨hB, _⟩, hτ⟩, _⟩⟩, hm⟩, _⟩, _⟩, _⟩, _⟩ := h
  have h0 : 0 ≤ scale.batchMassKg * Vec.ofList scale.taus j :=
    Rat.mul_nonneg (Rat.le_of_lt hB) (cpgOfList_nonneg hτ j)
  exact ⟨cpgOfList_nonneg hm j, by grind, by grind⟩

/-! ## Designated 500 kg batch sheet on a 0.1 kg grid (Tier 2) -/

/-- Every mass is a multiple of `1 / gridDen` kg. -/
def checkCpgOnGrid (gridDen : Nat) (masses : List Rat) : Bool :=
  masses.all (fun m => decide ((m * gridDen).den = 1))

def isDesignatedCpgScale (scale : CpgScaleSpec) : Bool := decide (scale = defaultCpgScale)

/-- The caller's limits are exactly the modeled baseline. -/
def isDesignatedCpgLimits (lim : CpgLimits) : Bool := decide (lim = defaultCpgLimits)

/-- The canonical bin assignment. -/
def canonicalCpgRoles : List CpgRole :=
  [.grainBase, .solubleFiber, .insolubleFiber, .cocoaFlavor, .nutSeed, .binderSyrup, .salt]

def isCanonicalCpgRoles (ss : List CpgIngredient) : Bool :=
  decide (ss.map (·.role) = canonicalCpgRoles)

def cpgNodup : List (List Char) → Bool
  | [] => true
  | x :: xs => !xs.contains x && cpgNodup xs

/-- Every trimmed name is non-blank and no two positions share a trimmed name. -/
def checkCpgNamesTrimmedDistinct (ss : List CpgIngredient) : Bool :=
  let ns := ss.map (fun s => cpgTrimName s.name)
  ns.all (· != []) && cpgNodup ns

theorem isDesignatedCpgLimits_sound {lim : CpgLimits} (h : isDesignatedCpgLimits lim = true) :
    lim = defaultCpgLimits := of_decide_eq_true h

theorem isDesignatedCpgScale_sound {scale : CpgScaleSpec} (h : isDesignatedCpgScale scale = true) :
    scale = defaultCpgScale := of_decide_eq_true h

theorem isCanonicalCpgRoles_length {ss : List CpgIngredient}
    (h : isCanonicalCpgRoles ss = true) : ss.length = 7 := by
  have h' := congrArg List.length (of_decide_eq_true h)
  simpa [canonicalCpgRoles] using h'

theorem defaultCpgScale_values :
    defaultCpgScale.batchMassKg = 500 ∧
    defaultCpgScale.taus = [1/1000, 1/1000, 1/1000, 1/1000, 1/1000, 1/1000, 1/10000] := ⟨rfl, rfl⟩

/-- Designated batch sheet: `defaultCpgLimits`, `defaultCpgScale`, the canonical role order,
    distinct non-blank trimmed names, the 0.1 kg grid, and `checkCpgBatch`. -/
def checkDesignatedCpgBatch (lim : CpgLimits) (ss : List CpgIngredient)
    (scale : CpgScaleSpec) (masses : List Rat) : Bool :=
  isDesignatedCpgLimits lim && isDesignatedCpgScale scale && isCanonicalCpgRoles ss &&
  checkCpgNamesTrimmedDistinct ss && checkCpgOnGrid 10 masses && checkCpgBatch lim ss scale masses

/-- `.invalid` whenever an input or any designation precondition fails. -/
def evaluateDesignatedCpgBatch (lim : CpgLimits) (ss : List CpgIngredient)
    (scale : CpgScaleSpec) (masses : List Rat) : Verdict :=
  if !checkCpgBatchInputsValid lim ss scale masses || !isDesignatedCpgLimits lim ||
      !isDesignatedCpgScale scale || !isCanonicalCpgRoles ss ||
      !checkCpgNamesTrimmedDistinct ss || !checkCpgOnGrid 10 masses then .invalid
  else if checkDesignatedCpgBatch lim ss scale masses then .verified
  else .indeterminate

theorem checkDesignatedCpgBatch_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {scale : CpgScaleSpec} {masses : List Rat}
    (h : checkDesignatedCpgBatch lim ss scale masses = true) :
    lim = defaultCpgLimits ∧ scale = defaultCpgScale ∧ isCanonicalCpgRoles ss = true ∧
    ss.length = 7 ∧ checkCpgNamesTrimmedDistinct ss = true ∧ checkCpgOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < ss.length, 0 ≤ m j ∧
        Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j) →
      CpgSlabCompliant lim (cpgBlendOf ss (fun j => m j / vsum ss.length m)) := by
  simp only [checkDesignatedCpgBatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hL, hS⟩, hR⟩, hN⟩, hgrid⟩, hb⟩ := h
  exact ⟨isDesignatedCpgLimits_sound hL, isDesignatedCpgScale_sound hS, hR,
    isCanonicalCpgRoles_length hR, hN, hgrid, checkCpgBatch_sound hb⟩

theorem checkCpgBatch_length {lim : CpgLimits} {ss : List CpgIngredient}
    {scale : CpgScaleSpec} {masses : List Rat} (h : checkCpgBatch lim ss scale masses = true) :
    masses.length = ss.length := by
  simp only [checkCpgBatch, checkCpgBatchInputsValid, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1

theorem checkDesignatedCpgBatch_length {lim : CpgLimits} {ss : List CpgIngredient}
    {scale : CpgScaleSpec} {masses : List Rat}
    (h : checkDesignatedCpgBatch lim ss scale masses = true) : masses.length = 7 := by
  have hs := checkDesignatedCpgBatch_sound h
  simp only [checkDesignatedCpgBatch, Bool.and_eq_true] at h
  rw [checkCpgBatch_length h.2, hs.2.2.2.1]

theorem evaluateDesignatedCpgBatch_verified_sound {lim : CpgLimits} {ss : List CpgIngredient}
    {scale : CpgScaleSpec} {masses : List Rat}
    (h : evaluateDesignatedCpgBatch lim ss scale masses = .verified) :
    checkDesignatedCpgBatch lim ss scale masses = true := by
  unfold evaluateDesignatedCpgBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

end RobustFormulation
