import RobustFormulation.SlabCore
import RobustFormulation.Checker

/-!
# Biosecurity supply-shock ration and mycotoxin defense (SPEC.md §11, Option 8A)

A fourth product category on the untouched, category-agnostic `SlabCore`. This module imports
only `SlabCore` and `Checker` (for `Interval`, `Verdict`, the certificate checkers and
`checkUnitInterval`) and never refers to the meat, dairy or CPG types.

* Each emergency depot commodity has COA intervals for five disjoint proximate mass fractions
  (fat, protein, available carbohydrate, fiber, moisture) and a residual (ash) interval; the five
  coordinates form `SlabCore.SlabBox 5` with `sumLo = 1 - residual.hi`, `sumHi = 1 - residual.lo`.
  Four trace attributes sit outside the slab: lysine (g/kg), vitamin A (µg RAE/kg), total
  aflatoxins (ppb = µg/kg) and deoxynivalenol / DON (ppb).
* A ration is a list of commodities with free weights in kg per person-day (not a unit sum):
  `minRationKg ≤ Σ x ≤ maxRationKg`, with per-position depot stock caps `x j ≤ caps j`.
* `bioRowWith`: the canonical LP with `11 + n` rows (rows 0–1 ration mass, 2–10 nutrition and
  toxin rows, `11 + j` the stock cap of position `j`; 18 rows for the seven-commodity depot).
* Two-layer mycotoxin defense: a per-lot quarantine inside `checkBioCommodityValid`
  (`aflatoxin.hi ≤ 20 ppb`, `don.hi ≤ 1000 ppb`, which makes blending-down impossible,
  `bioCompliant_avgAflatoxin_le`) and the aggregate parent-DON ration budget row 8.
* Two limit profiles (Gate 3 `P8-01`, Option C): `defaultBioLimits` is the historical 500 µg /
  Sphere 2011 house profile behind the frozen Phase 8 ledger (SPEC.md §11.4), and
  `sphere2018BioLimits` is the Sphere Handbook 2018 Appendix 6 profile (550 µg RAE vitamin A)
  with its own designated tiers (SPEC.md §11.5).
* A 1,000-person-day depot batch (`BioDepotSpec`) with an exact non-negative mass box
  (`P τ j ≤ M j`), closed bins (`τ j = 0 → M j = 0`), 0.1 kg-grid sheets and three verification
  tiers: generic `evaluateBioDepotBatch`, designated `evaluateDesignatedBioDepotBatch` and the
  frozen `evaluateFrozenBioDepotSheet` in the generated Phase 8 witness module.

**Trusted computing base (outside what is proved here; SPEC.md §11.2, §11.5).** Supplier COA
honesty and bulk-grain mycotoxin hot-spot sampling variance (FAO sampling review, ch. 5);
DIAAS / PDCAAS protein digestibility (lysine is gross compositional lysine); cooking nutrient
losses and hydration-water safety; acetylated / modified DON (3-Ac-DON, 15-Ac-DON, DON-3-G) and
toxins not modeled (fumonisins, ochratoxin A, T-2 / HT-2); preformed versus carotenoid vitamin A
(vitamin A is counted in µg RAE, an activity unit, not compound mass, and all of it is counted
against the preformed-vitamin-A upper limit); body weight, age and pregnancy heterogeneity (a
60 kg reference adult); micronutrients beyond vitamin A (vitamin C, iron, folate, iodine,
B vitamins); water activity (`a_w`) and microbial shelf stability (only weighted-average bulk
moisture is bounded); spoilage or mold growth outside the declared COA bounds; depot scoop errors
outside `± P τ j`; and homogeneous mixing with equal division of a batch into individual portions.

**Scope of the screens (Gate 3 `P8-02a`, `P8-03`, `P8-08`).** Fiber is counted at `0 kcal/g`.
That is conservative only for the energy floor (row 2); it is anti-conservative for the minimum
protein and fat energy shares (rows 3–4), because fermentable fiber (about 2 kcal/g, FAO Food and
Nutrition Paper 77) raises total energy without adding protein or fat. `bKcalKWith`,
`bProtShareKWith` and `bFatShareKWith` take the fiber energy factor as a parameter for
sensitivity checks. Row 8 is a parent-DON-only ration budget (`≤ 60 µg/person-day`, a 60 kg
reference adult with zero background diet); JECFA's 72nd meeting (2010) set a group PMTDI of
`1 µg/kg bw/day` for DON plus 3-Ac-DON and 15-Ac-DON (DON-3-glucoside excluded), so equivalence
with the group PMTDI needs external assays of the acetylated forms and of background exposure.
FDA's `1 ppm` DON advisory applies to finished wheat products for human consumption; the
`1,000 ppb` per-lot screen on non-wheat stocks is project screening policy. Layer-1 lot
rejection is a conservative COA interval screen (in the spirit of 21 CFR 117.110(b), which
forbids blending an adulterated lot with clean food whatever the final level); it is not a legal
adulteration finding under 21 U.S.C. 342(a)(1), supplier authentication or a validation of
representative bulk sampling.

**Observations, not invariants (Gate 3 `P8-12`).** Trace components (`µg/kg`) totalling under
0.03% of commodity mass is an observation on `data/biosecurity_ration_stocks.csv`, not a kernel
invariant. `maxSugarKg` caps the `.sugarStaple` role only, not sugars inside other commodities.

Names carry a `bio` / `Bio` / `b` prefix so the module coexists with the earlier categories.
-/

namespace RobustFormulation

/-! ## Domain types -/

inductive BioRole where
  | cerealWheat
  | cerealMaize
  | legumePulse
  | oilFortified
  | sugarStaple
  | premixFortif
  | resilientProtein
  deriving Repr, DecidableEq, BEq

/-- One depot commodity. Proximate fractions in `[0, 1]` (kg per kg); `lysine` g/kg; `vitA`
    µg RAE/kg; `aflatoxin` and `don` ppb (µg/kg); `costPerKg` USD/kg. -/
structure BioCommodity where
  name : String
  role : BioRole
  fat : Interval
  protein : Interval
  availCarb : Interval
  fiber : Interval
  moisture : Interval
  residual : Interval
  lysine : Interval
  vitA : Interval
  aflatoxin : Interval
  don : Interval
  costPerKg : Rat
  deriving Repr, DecidableEq

/-- A realized proximate composition (kg per kg). -/
structure BioComp where
  fat : Rat
  protein : Rat
  availCarb : Rat
  fiber : Rat
  moisture : Rat
  deriving Repr, DecidableEq

structure BioLimits where
  minRationKg : Rat
  maxRationKg : Rat
  minKcal : Rat
  minProtShare : Rat
  minFatShare : Rat
  minLysineG : Rat
  minVitAUg : Rat
  maxVitAUg : Rat
  maxDonUg : Rat
  maxMoisture : Rat
  maxSugarKg : Rat
  maxLotAflatoxinPpb : Rat
  maxLotDonPpb : Rat
  deriving Repr, DecidableEq

/-- **Historical 500 µg / Sphere 2011 house profile** (per person-day, a 60 kg reference adult).
    It is kept unchanged because the twelve frozen Phase 8 targets of SPEC.md §11.4 were
    certified against it (Gate 3 `P8-01`, Option C). The current Sphere Handbook (2018),
    Appendix 6 (PDF p. 260) sets `2,100 kcal`, `53 g` (`10%`) protein, `40 g` (`17%`) fat and
    **`550 µg` RAE vitamin A**; that profile is `sphere2018BioLimits`. The `500 µg` value is the
    older Sphere 2011 / WHO 2000 planning figure.

    **Nutritional adequacy:** energy `≥ 2,100 kcal`, protein `≥ 10%` and fat `≥ 17%` of energy
    (Sphere 2018 Appendix 6; its rounded `53 g` and `40 g` are `52.5 g` and `39.67 g` at
    `2,100 kcal`), vitamin A `≥ 500 µg RAE` (historical); lysine `≥ 30 mg/kg bw × 60 kg = 1.8 g`
    (WHO/FAO/UNU 2007, TRS 935, Table 23; gross compositional lysine, no DIAAS / PDCAAS
    correction); vitamin A `≤ 3,000 µg RAE` (NASEM / IOM DRI 2001 tolerable upper intake, which
    applies to preformed vitamin A; applied conservatively here to all vitamin A, counted in RAE,
    an activity unit); refined sugar `≤ 50 g` on the `.sugarStaple` role only (WHO 2015 free
    sugars). **Food defense:** per-lot total aflatoxins `≤ 20 ppb` (FDA CPG Sec. 555.400 action
    level; 21 U.S.C. 342(a)(1) has no numeric threshold; 21 CFR 117.110(b) forbids blending an
    adulterated lot down) and per-lot DON `≤ 1,000 ppb` (FDA 2010 advisory for finished wheat
    products; project screening policy on non-wheat stocks); **parent-DON-only** ration budget
    `≤ 60 µg` (`1 µg/kg bw × 60 kg`, zero background diet; JECFA 72nd meeting 2010 set a group
    PMTDI for DON + 3-Ac-DON + 15-Ac-DON, so group equivalence needs external assays).
    **Logistics:** ration mass in `[0.25, 0.65] kg`, weighted-average bulk moisture `≤ 12%`
    (not a water-activity or shelf-life certification).

    **Excluded (outside the trusted base):** supplier COA honesty and mycotoxin sampling
    variance, protein digestibility (DIAAS / PDCAAS), cooking losses and water safety, modified
    DON and unmodeled toxins, preformed versus carotenoid vitamin A, body-weight / age /
    pregnancy heterogeneity, micronutrients other than vitamin A, water activity, spoilage
    outside the COA bounds, and depot scoop errors outside `± P τ j` (see the module header). -/
def defaultBioLimits : BioLimits :=
  { minRationKg := 1/4, maxRationKg := 13/20, minKcal := 2100, minProtShare := 1/10,
    minFatShare := 17/100, minLysineG := 9/5, minVitAUg := 500, maxVitAUg := 3000,
    maxDonUg := 60, maxMoisture := 3/25, maxSugarKg := 1/20, maxLotAflatoxinPpb := 20,
    maxLotDonPpb := 1000 }

/-- **Sphere Handbook (2018) profile** (Gate 3 `P8-01`, Option C; SPEC.md §11.5): the historical
    profile with the Appendix 6 (PDF p. 260) initial population-planning vitamin A requirement
    `550 µg RAE/person-day`. Every other limit is unchanged. -/
def sphere2018BioLimits : BioLimits := { defaultBioLimits with minVitAUg := 550 }

theorem sphere2018BioLimits_values :
    sphere2018BioLimits.minVitAUg = 550 ∧ defaultBioLimits.minVitAUg = 500 ∧
    { sphere2018BioLimits with minVitAUg := 500 } = defaultBioLimits := ⟨rfl, rfl, rfl⟩

/-- Peacetime depot stocks (kg per person-day; microbial protein not deployed). -/
def baselineCaps : List Rat := [7/20, 7/20, 3/20, 2/25, 1/20, 1/100, 0]
/-- Legume blight / trade quarantine: no dried lentils. -/
def shockCaps : List Rat := [7/20, 7/20, 0, 2/25, 1/20, 1/100, 0]
/-- Shock plus the single-cell microbial-protein countermeasure (`≤ 0.06 kg`). -/
def rescueCaps : List Rat := [7/20, 7/20, 0, 2/25, 1/20, 1/100, 3/50]

/-- Weights in kg per person-day (free total). -/
abbrev BioRation := List (BioCommodity × Rat)

/-! ## The proximate slab `SlabBox 5` -/

def BioCommodity.loVec (s : BioCommodity) : Nat → Rat
  | 0 => s.fat.lo
  | 1 => s.protein.lo
  | 2 => s.availCarb.lo
  | 3 => s.fiber.lo
  | 4 => s.moisture.lo
  | _ => 0

def BioCommodity.hiVec (s : BioCommodity) : Nat → Rat
  | 0 => s.fat.hi
  | 1 => s.protein.hi
  | 2 => s.availCarb.hi
  | 3 => s.fiber.hi
  | 4 => s.moisture.hi
  | _ => 0

/-- Five COA intervals with `1 - residual.hi ≤ Σ ≤ 1 - residual.lo`. -/
def BioCommodity.toSlabBox (s : BioCommodity) : SlabBox 5 :=
  ⟨s.loVec, s.hiVec, 1 - s.residual.hi, 1 - s.residual.lo⟩

def BioComp.toVec (c : BioComp) : Nat → Rat
  | 0 => c.fat
  | 1 => c.protein
  | 2 => c.availCarb
  | 3 => c.fiber
  | 4 => c.moisture
  | _ => 0

def bioSum (c : BioComp) : Rat := c.fat + c.protein + c.availCarb + c.fiber + c.moisture

def BioComp.InBioBox (c : BioComp) (s : BioCommodity) : Prop :=
  inInterval c.fat s.fat ∧ inInterval c.protein s.protein ∧ inInterval c.availCarb s.availCarb ∧
  inInterval c.fiber s.fiber ∧ inInterval c.moisture s.moisture

/-- Inside the COA box with the residual closing the mass. -/
def BioComp.InBioSlab (c : BioComp) (s : BioCommodity) : Prop :=
  c.InBioBox s ∧ 1 - s.residual.hi ≤ bioSum c ∧ bioSum c ≤ 1 - s.residual.lo

instance (c : BioComp) (s : BioCommodity) : Decidable (c.InBioSlab s) := by
  unfold BioComp.InBioSlab BioComp.InBioBox inInterval; infer_instance

theorem vsum_five (f : Nat → Rat) : vsum 5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [vsum]; grind

theorem BioComp.vec_bounds {c : BioComp} {s : BioCommodity} (h : c.InBioBox s) :
    ∀ i < 5, s.toSlabBox.lo i ≤ c.toVec i ∧ c.toVec i ≤ s.toSlabBox.hi i := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  intro i hi
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | n + 5, h => exact absurd h (by omega)

theorem BioComp.inSlab_of {c : BioComp} {s : BioCommodity} (h : c.InBioSlab s) :
    s.toSlabBox.InSlab c.toVec := by
  refine ⟨BioComp.vec_bounds h.1, ?_, ?_⟩ <;>
    simp only [BioCommodity.toSlabBox, vsum_five, BioComp.toVec] <;>
    grind [h.2.1, h.2.2, bioSum]

/-- A linear functional on the five proximate coordinates (per kg of commodity). -/
structure BioLinCoeff where
  fat : Rat
  protein : Rat
  availCarb : Rat
  fiber : Rat
  moisture : Rat
  deriving Repr, DecidableEq

def BioLinCoeff.eval (k : BioLinCoeff) (c : BioComp) : Rat :=
  k.fat * c.fat + k.protein * c.protein + k.availCarb * c.availCarb + k.fiber * c.fiber +
  k.moisture * c.moisture

def BioLinCoeff.toVec (k : BioLinCoeff) : Nat → Rat
  | 0 => k.fat
  | 1 => k.protein
  | 2 => k.availCarb
  | 3 => k.fiber
  | 4 => k.moisture
  | _ => 0

theorem BioLinCoeff.eval_eq_vsum (k : BioLinCoeff) (c : BioComp) :
    k.eval c = vsum 5 (fun i => k.toVec i * c.toVec i) := by
  rw [vsum_five]; simp only [BioLinCoeff.eval, BioLinCoeff.toVec, BioComp.toVec]

/-- Exact slab upper bound (`SlabCore.slabUpper 5`). -/
def BioLinCoeff.bSlabUpper (k : BioLinCoeff) (s : BioCommodity) : Rat :=
  slabUpper 5 k.toVec s.toSlabBox

def BioLinCoeff.bSlabLower (k : BioLinCoeff) (s : BioCommodity) : Rat :=
  slabLower 5 k.toVec s.toSlabBox

/-- Independent-box upper bound (ignores the residual closure). -/
def BioLinCoeff.bBoxUpper (k : BioLinCoeff) (s : BioCommodity) : Rat :=
  boxUpper 5 k.toVec s.toSlabBox

def BioLinCoeff.bBoxLower (k : BioLinCoeff) (s : BioCommodity) : Rat :=
  -boxUpper 5 (fun i => -k.toVec i) s.toSlabBox

theorem bEval_le_slabUpper (k : BioLinCoeff) {c : BioComp} {s : BioCommodity}
    (h : c.InBioSlab s) : k.eval c ≤ k.bSlabUpper s := by
  rw [k.eval_eq_vsum]; exact eval_le_slabUpper _ (BioComp.inSlab_of h)

theorem bSlabLower_le_eval (k : BioLinCoeff) {c : BioComp} {s : BioCommodity}
    (h : c.InBioSlab s) : k.bSlabLower s ≤ k.eval c := by
  rw [k.eval_eq_vsum]; exact slabLower_le_eval _ (BioComp.inSlab_of h)

theorem bioBoxUpper_bound (n : Nat) (k : Nat → Rat) (s : SlabBox n) (c : Nat → Rat)
    (h : ∀ i < n, s.lo i ≤ c i ∧ c i ≤ s.hi i) : vsum n (fun i => k i * c i) ≤ boxUpper n k s :=
  vsum_le (fun i hi => mul_le_ite_upper (h i hi).1 (h i hi).2)

theorem bEval_le_boxUpper (k : BioLinCoeff) {c : BioComp} {s : BioCommodity}
    (h : c.InBioBox s) : k.eval c ≤ k.bBoxUpper s := by
  rw [k.eval_eq_vsum]; exact bioBoxUpper_bound 5 _ _ _ (BioComp.vec_bounds h)

theorem bBoxLower_le_eval (k : BioLinCoeff) {c : BioComp} {s : BioCommodity}
    (h : c.InBioBox s) : k.bBoxLower s ≤ k.eval c := by
  have h1 := bioBoxUpper_bound 5 (fun i => -k.toVec i) s.toSlabBox c.toVec (BioComp.vec_bounds h)
  have e : vsum 5 (fun i => -k.toVec i * c.toVec i) = -vsum 5 (fun i => k.toVec i * c.toVec i) := by
    rw [← vsum_neg]; exact vsum_congr (fun i _ => by grind)
  rw [e] at h1
  simp only [BioLinCoeff.bBoxLower]; rw [k.eval_eq_vsum]; grind

/-- Energy, kcal per kg (9 / 4 / 4 kcal per g; fiber at 0 kcal/g). Counting fiber at 0 kcal/g is
    conservative **only** for the minimum-energy row (row 2). It is **anti-conservative** for the
    minimum protein and fat energy shares (rows 3–4): fermentable fiber (about 2 kcal/g =
    2,000 kcal/kg, FAO Food and Nutrition Paper 77) raises total energy without adding protein
    or fat, so a share computed against this `kcal` can overstate the true share (Gate 3
    `P8-02a`; see `bKcalKWith`). -/
def bKcalK : BioLinCoeff := ⟨9000, 4000, 4000, 0, 0⟩
def bProteinK : BioLinCoeff := ⟨0, 1, 0, 0, 0⟩
def bFatK : BioLinCoeff := ⟨1, 0, 0, 0, 0⟩
def bMoistureK : BioLinCoeff := ⟨0, 0, 0, 0, 1⟩
/-- `4000 · protein − p · kcal` (protein energy share `≥ p` cleared of the ratio, with fiber at
    0 kcal/g, which is anti-conservative for this share; see `bKcalK`). For `p = 1/10` this is
    `100 · ⟨-9, 36, -4, 0, 0⟩` (SPEC.md §11.1). -/
def bProtShareK (p : Rat) : BioLinCoeff := ⟨-9000 * p, 4000 * (1 - p), -4000 * p, 0, 0⟩
/-- `9000 · fat − f · kcal` (fiber at 0 kcal/g, anti-conservative for this share; see `bKcalK`).
    For `f = 17/100` this is `10 · ⟨747, -68, -68, 0, 0⟩`. -/
def bFatShareK (f : Rat) : BioLinCoeff := ⟨9000 * (1 - f), -4000 * f, -4000 * f, 0, 0⟩

theorem bProtShareK_eval (p : Rat) (c : BioComp) :
    (bProtShareK p).eval c = 4000 * bProteinK.eval c - p * bKcalK.eval c := by
  simp only [BioLinCoeff.eval, bProtShareK, bProteinK, bKcalK]; grind

theorem bFatShareK_eval (f : Rat) (c : BioComp) :
    (bFatShareK f).eval c = 9000 * bFatK.eval c - f * bKcalK.eval c := by
  simp only [BioLinCoeff.eval, bFatShareK, bFatK, bKcalK]; grind

/-! ### Fiber-energy sensitivity (Gate 3 `P8-02a`)

The canonical rows keep `fibKcal = 0` (all twelve frozen targets are unchanged). The `With`
functionals take the fiber energy factor `fibKcal` (kcal per kg of fiber, e.g. `2000` for the
FAO Food and Nutrition Paper 77 convention of 2 kcal/g) so a lot can be checked under both
conventions. A robust formulation over an uncertain factor in `[0, 2000]` is deferred
(Track E, `P8-02b`). -/

/-- Energy with fiber at `fibKcal` kcal per kg of fiber. -/
def bKcalKWith (fibKcal : Rat) : BioLinCoeff := ⟨9000, 4000, 4000, fibKcal, 0⟩
/-- `4000 · protein − p · kcal` with fiber at `fibKcal` kcal/kg. -/
def bProtShareKWith (p fibKcal : Rat) : BioLinCoeff :=
  ⟨-9000 * p, 4000 * (1 - p), -4000 * p, -fibKcal * p, 0⟩
/-- `9000 · fat − f · kcal` with fiber at `fibKcal` kcal/kg. -/
def bFatShareKWith (f fibKcal : Rat) : BioLinCoeff :=
  ⟨9000 * (1 - f), -4000 * f, -4000 * f, -fibKcal * f, 0⟩

theorem bKcalKWith_zero : bKcalKWith 0 = bKcalK := rfl

theorem bProtShareKWith_zero (p : Rat) : bProtShareKWith p 0 = bProtShareK p := by
  simp only [bProtShareKWith, bProtShareK, BioLinCoeff.mk.injEq]; grind

theorem bFatShareKWith_zero (f : Rat) : bFatShareKWith f 0 = bFatShareK f := by
  simp only [bFatShareKWith, bFatShareK, BioLinCoeff.mk.injEq]; grind

theorem bKcalKWith_eval (fibKcal : Rat) (c : BioComp) :
    (bKcalKWith fibKcal).eval c = bKcalK.eval c + fibKcal * c.fiber := by
  simp only [BioLinCoeff.eval, bKcalKWith, bKcalK]; grind

theorem bProtShareKWith_eval (p fibKcal : Rat) (c : BioComp) :
    (bProtShareKWith p fibKcal).eval c = 4000 * bProteinK.eval c - p * (bKcalKWith fibKcal).eval c := by
  simp only [BioLinCoeff.eval, bProtShareKWith, bProteinK, bKcalKWith]; grind

theorem bFatShareKWith_eval (f fibKcal : Rat) (c : BioComp) :
    (bFatShareKWith f fibKcal).eval c = 9000 * bFatK.eval c - f * (bKcalKWith fibKcal).eval c := by
  simp only [BioLinCoeff.eval, bFatShareKWith, bFatK, bKcalKWith]; grind

/-! ## Ration sums and realizations -/

def bLinSum (g : BioCommodity → Rat) : BioRation → Rat
  | [] => 0
  | (s, x) :: ls => x * g s + bLinSum g ls

/-- Position-indexed sum: the coefficient of the lot at position `k + i` is `g (k + i) s`. -/
def bIdxSumFrom (g : Nat → BioCommodity → Rat) : Nat → BioRation → Rat
  | _, [] => 0
  | k, (s, x) :: ls => x * g k s + bIdxSumFrom g (k + 1) ls

def bioRoleInd (r : BioRole) (s : BioCommodity) : Rat := if s.role = r then 1 else 0

def bWeightSum (b : BioRation) : Rat := bLinSum (fun _ => 1) b

def bRoleSum (r : BioRole) (b : BioRation) : Rat := bLinSum (bioRoleInd r) b

/-- Weight (kg per person-day) at position `j`, `0` past the end. -/
def bWeightAt (b : BioRation) (j : Nat) : Rat := (b.map (·.2)).getD j 0

def BioWeightsNonneg (b : BioRation) : Prop := ∀ l ∈ b, 0 ≤ l.2

def bRealSum (k : BioLinCoeff) : BioRation → List BioComp → Rat
  | (_, x) :: ls, c :: cs => x * k.eval c + bRealSum k ls cs
  | _, _ => 0

/-- Daily trace amount `Σ x i · t i` (g, µg) for per-lot concentrations `t`. -/
def bTrSum : BioRation → List Rat → Rat
  | (_, x) :: ls, t :: ts => x * t + bTrSum ls ts
  | _, _ => 0

def BioRealizesWith (P : BioComp → BioCommodity → Prop) : BioRation → List BioComp → Prop
  | [], [] => True
  | l :: ls, c :: cs => P c l.1 ∧ BioRealizesWith P ls cs
  | _, _ => False

/-- Every lot inside its COA box with the residual closing the mass. -/
def RealizesBio (b : BioRation) (r : List BioComp) : Prop := BioRealizesWith BioComp.InBioSlab b r

/-- Every lot inside its COA box (residual closure ignored). -/
def RealizesBioBox (b : BioRation) (r : List BioComp) : Prop := BioRealizesWith BioComp.InBioBox b r

/-- Every lot's trace concentration lies in the interval selected by `f`. -/
def RealizesTr (f : BioCommodity → Interval) : BioRation → List Rat → Prop
  | [], [] => True
  | l :: ls, t :: ts => inInterval t (f l.1) ∧ RealizesTr f ls ts
  | _, _ => False

theorem bLinSum_neg (g : BioCommodity → Rat) (b : BioRation) :
    bLinSum (fun s => -g s) b = -bLinSum g b := by
  induction b with
  | nil => simp only [bLinSum]; grind
  | cons l ls ih => obtain ⟨s, x⟩ := l; simp only [bLinSum]; rw [ih]; grind

theorem bLinSum_sub_const (c : Rat) (g : BioCommodity → Rat) (b : BioRation) :
    bLinSum (fun s => c - g s) b = c * bWeightSum b - bLinSum g b := by
  induction b with
  | nil => simp only [bLinSum, bWeightSum]; grind
  | cons l ls ih =>
      obtain ⟨s, x⟩ := l
      simp only [bWeightSum, bLinSum] at ih ⊢; rw [ih]; grind

theorem bIdxSumFrom_const (g : BioCommodity → Rat) :
    ∀ (k : Nat) (b : BioRation), bIdxSumFrom (fun _ s => g s) k b = bLinSum g b
  | _, [] => rfl
  | k, (s, x) :: ls => by simp only [bIdxSumFrom, bLinSum]; rw [bIdxSumFrom_const g (k + 1) ls]

/-- The cap row picks out the weight at position `j`. -/
theorem bIdxSumFrom_delta (c : Rat) (j : Nat) :
    ∀ (k : Nat) (b : BioRation),
      bIdxSumFrom (fun j' _ => if j' = j then c else 0) k b =
        if k ≤ j then c * (b.map (·.2)).getD (j - k) 0 else 0
  | k, [] => by simp only [bIdxSumFrom, List.map_nil, List.getD_nil]; split <;> grind
  | k, (s, x) :: ls => by
      simp only [bIdxSumFrom]
      rw [bIdxSumFrom_delta c j (k + 1) ls]
      by_cases hkj : k = j
      · subst hkj; simp [show ¬ k + 1 ≤ k by omega] <;> grind
      · by_cases hlt : k < j
        · have e : j - k = (j - (k + 1)) + 1 := by omega
          simp only [List.map_cons, e, List.getD_cons_succ]
          simp [hkj, show k + 1 ≤ j by omega, show k ≤ j by omega] <;> grind
        · simp [hkj, show ¬ k + 1 ≤ j by omega, show ¬ k ≤ j by omega] <;> grind

theorem bioWeights_cons {s : BioCommodity} {x : Rat} {ls : BioRation}
    (hw : BioWeightsNonneg ((s, x) :: ls)) : 0 ≤ x ∧ BioWeightsNonneg ls :=
  ⟨hw (s, x) (by simp), fun l hl => hw l (by simp [hl])⟩

theorem bRealSum_le_bLinSum {P : BioComp → BioCommodity → Prop} {k : BioLinCoeff}
    {U : BioCommodity → Rat} (hU : ∀ s c, P c s → k.eval c ≤ U s) :
    ∀ (b : BioRation) (r : List BioComp), BioWeightsNonneg b → BioRealizesWith P b r →
      bRealSum k b r ≤ bLinSum U b
  | [], [], _, _ => by simp only [bRealSum, bLinSum]; grind
  | [], _ :: _, _, hr => by simp [BioRealizesWith] at hr
  | _ :: _, [], _, hr => by simp [BioRealizesWith] at hr
  | (s, x) :: ls, c :: cs, hw, hr => by
      obtain ⟨hx, hls⟩ := bioWeights_cons hw
      have ih := bRealSum_le_bLinSum hU ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left (hU s c hr.1) hx
      simp only [bRealSum, bLinSum]; grind

theorem bLinSum_le_bRealSum {P : BioComp → BioCommodity → Prop} {k : BioLinCoeff}
    {L : BioCommodity → Rat} (hL : ∀ s c, P c s → L s ≤ k.eval c) :
    ∀ (b : BioRation) (r : List BioComp), BioWeightsNonneg b → BioRealizesWith P b r →
      bLinSum L b ≤ bRealSum k b r
  | [], [], _, _ => by simp only [bRealSum, bLinSum]; grind
  | [], _ :: _, _, hr => by simp [BioRealizesWith] at hr
  | _ :: _, [], _, hr => by simp [BioRealizesWith] at hr
  | (s, x) :: ls, c :: cs, hw, hr => by
      obtain ⟨hx, hls⟩ := bioWeights_cons hw
      have ih := bLinSum_le_bRealSum hL ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left (hL s c hr.1) hx
      simp only [bRealSum, bLinSum]; grind

/-- `bRealSum` is linear in the functional. -/
theorem bRealSum_comb {k k1 k2 : BioLinCoeff} {α β : Rat}
    (hk : ∀ c, k.eval c = α * k1.eval c - β * k2.eval c) :
    ∀ (b : BioRation) (r : List BioComp),
      bRealSum k b r = α * bRealSum k1 b r - β * bRealSum k2 b r
  | [], _ => by simp only [bRealSum]; grind
  | _ :: _, [] => by simp only [bRealSum]; grind
  | (s, x) :: ls, c :: cs => by
      simp only [bRealSum]; rw [bRealSum_comb hk ls cs, hk c]; grind

theorem bTrSum_le (f : BioCommodity → Interval) :
    ∀ (b : BioRation) (t : List Rat), BioWeightsNonneg b → RealizesTr f b t →
      bTrSum b t ≤ bLinSum (fun s => (f s).hi) b
  | [], [], _, _ => by simp only [bTrSum, bLinSum]; grind
  | [], _ :: _, _, hr => by simp [RealizesTr] at hr
  | _ :: _, [], _, hr => by simp [RealizesTr] at hr
  | (s, x) :: ls, v :: vs, hw, hr => by
      obtain ⟨hx, hls⟩ := bioWeights_cons hw
      have ih := bTrSum_le f ls vs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left hr.1.2 hx
      simp only [bTrSum, bLinSum]; grind

theorem bTrSum_ge (f : BioCommodity → Interval) :
    ∀ (b : BioRation) (t : List Rat), BioWeightsNonneg b → RealizesTr f b t →
      bLinSum (fun s => (f s).lo) b ≤ bTrSum b t
  | [], [], _, _ => by simp only [bTrSum, bLinSum]; grind
  | [], _ :: _, _, hr => by simp [RealizesTr] at hr
  | _ :: _, [], _, hr => by simp [RealizesTr] at hr
  | (s, x) :: ls, v :: vs, hw, hr => by
      obtain ⟨hx, hls⟩ := bioWeights_cons hw
      have ih := bTrSum_ge f ls vs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left hr.1.1 hx
      simp only [bTrSum, bLinSum]; grind

/-- Trace amounts bounded per lot by a common constant `C` sum to at most `C · Σ x`. -/
theorem bTrSum_le_const {f : BioCommodity → Interval} {C : Rat} :
    ∀ (b : BioRation) (t : List Rat), BioWeightsNonneg b → RealizesTr f b t →
      (∀ l ∈ b, (f l.1).hi ≤ C) → bTrSum b t ≤ C * bWeightSum b
  | [], [], _, _, _ => by simp only [bTrSum, bWeightSum, bLinSum]; grind
  | [], _ :: _, _, hr, _ => by simp [RealizesTr] at hr
  | _ :: _, [], _, hr, _ => by simp [RealizesTr] at hr
  | (s, x) :: ls, v :: vs, hw, hr, hC => by
      obtain ⟨hx, hls⟩ := bioWeights_cons hw
      have ih := bTrSum_le_const ls vs hls hr.2 (fun l hl => hC l (by simp [hl]))
      have hv : v ≤ C := Rat.le_trans hr.1.2 (hC (s, x) (by simp))
      have h1 := Rat.mul_le_mul_of_nonneg_left hv hx
      simp only [bTrSum, bWeightSum, bLinSum] at ih ⊢; grind


/-! ## Day-1 input validation and the per-lot quarantine (Layer 1) -/

/-- Name with leading and trailing ASCII `Char.isWhitespace` (space, tab, CR, LF) removed, as a
    character list (kernel-reducible, the Phase 6/7 boundary). Full Unicode hygiene (control and
    format characters, invisible names, names made only of combining marks or variation
    selectors such as U+FE0F, NFC duplicates) is enforced at CSV ingestion in
    `python/solve_and_emit.py`, not here (Gate 3 `P8-11`): a name like `"️"` is non-blank
    to this trim, so runtime callers that bypass the CSV must supply clean names. -/
def bioTrimName (n : String) : List Char :=
  ((n.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- `0 ≤ lo ≤ hi` (trace concentrations have no upper unit bound). -/
def bioNonnegIv (iv : Interval) : Bool := decide (0 ≤ iv.lo) && decide (iv.lo ≤ iv.hi)

/-- Lot validity and **Layer-1 quarantine**: non-blank trimmed name, non-negative cost, six unit
    proximate / residual intervals, four non-negative trace intervals, the lysine containment
    `lysine.hi ≤ 1000 · protein.lo`, per-lot aflatoxin `≤ maxLotAflatoxinPpb` and DON
    `≤ maxLotDonPpb` (an adulterated lot is rejected before any blending, as 21 CFR 117.110(b)
    requires), and a non-empty slab.

    The quarantine is a conservative screen on the declared COA interval ceilings: it is not a
    legal adulteration finding (21 U.S.C. 342(a)(1); FDA CPG Sec. 555.400 is an action level),
    it does not authenticate the supplier or the COA, and it does not validate that the COA came
    from a representative bulk sample (mycotoxin hot spots dominate analytical error, FAO
    sampling review ch. 5). -/
def checkBioCommodityValid (lim : BioLimits) (s : BioCommodity) : Bool :=
  !(bioTrimName s.name).isEmpty && decide (0 ≤ s.costPerKg) &&
  checkUnitInterval s.fat && checkUnitInterval s.protein && checkUnitInterval s.availCarb &&
  checkUnitInterval s.fiber && checkUnitInterval s.moisture && checkUnitInterval s.residual &&
  bioNonnegIv s.lysine && bioNonnegIv s.vitA && bioNonnegIv s.aflatoxin && bioNonnegIv s.don &&
  decide (s.lysine.hi ≤ 1000 * s.protein.lo) &&
  decide (s.aflatoxin.hi ≤ lim.maxLotAflatoxinPpb) && decide (s.don.hi ≤ lim.maxLotDonPpb) &&
  checkSlabBoxValid s.toSlabBox

theorem checkBioCommodityValid_sound {lim : BioLimits} {s : BioCommodity}
    (h : checkBioCommodityValid lim s = true) :
    s.lysine.hi ≤ 1000 * s.protein.lo ∧ s.aflatoxin.hi ≤ lim.maxLotAflatoxinPpb ∧
    s.don.hi ≤ lim.maxLotDonPpb ∧ s.toSlabBox.Valid := by
  simp only [checkBioCommodityValid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.2, h.1.1.2, h.1.2, checkSlabBoxValid_sound h.2⟩

/-- **Lysine containment.** Every admissible lot of a valid commodity has at most as much lysine
    (kg/kg) as protein. -/
theorem bioLysine_le_protein {lim : BioLimits} {s : BioCommodity} {c : BioComp} {lys : Rat}
    (hv : checkBioCommodityValid lim s = true) (hc : c.InBioBox s) (hl : inInterval lys s.lysine) :
    lys / 1000 ≤ c.protein := by
  have h1 := (checkBioCommodityValid_sound hv).1
  have h2 := hc.2.1.1
  exact slab_div_le_of_le_mul (by decide) (by grind [hl.2])

/-- Ration mass band, shares in `[0, 1]`, ordered vitamin A band, non-negative thresholds.
    `0 ≤ minKcal` (not `0 < minKcal`) is kept so cleared custom profiles stay valid; with
    `minKcal = 0` the cleared energy-share rows can be vacuous (Gate 3 `P8-07`; see
    `bioCompliant_protShare_ge`). -/
def checkBioLimitsValid (lim : BioLimits) : Bool :=
  decide (0 < lim.minRationKg) && decide (lim.minRationKg ≤ lim.maxRationKg) &&
  decide (0 ≤ lim.minKcal) && decide (0 ≤ lim.minProtShare) && decide (lim.minProtShare ≤ 1) &&
  decide (0 ≤ lim.minFatShare) && decide (lim.minFatShare ≤ 1) && decide (0 ≤ lim.minLysineG) &&
  decide (0 ≤ lim.minVitAUg) && decide (lim.minVitAUg ≤ lim.maxVitAUg) &&
  decide (0 ≤ lim.maxDonUg) && decide (0 ≤ lim.maxMoisture) && decide (lim.maxMoisture ≤ 1) &&
  decide (0 ≤ lim.maxSugarKg) && decide (0 ≤ lim.maxLotAflatoxinPpb) &&
  decide (0 ≤ lim.maxLotDonPpb)

def checkBioLineValid (lim : BioLimits) (l : BioCommodity × Rat) : Bool :=
  decide (0 ≤ l.2) && checkBioCommodityValid lim l.1

def bioSameMeta (a c : BioCommodity) : Bool :=
  a.role == c.role && a.fat == c.fat && a.protein == c.protein && a.availCarb == c.availCarb &&
  a.fiber == c.fiber && a.moisture == c.moisture && a.residual == c.residual &&
  a.lysine == c.lysine && a.vitA == c.vitA && a.aflatoxin == c.aflatoxin && a.don == c.don &&
  a.costPerKg == c.costPerKg

/-- Lines sharing a trimmed name agree on role, all ten intervals and cost. -/
def checkBioDuplicatesConsistent (b : BioRation) : Bool :=
  b.all fun l => b.all fun l' => bioTrimName l.1.name != bioTrimName l'.1.name || bioSameMeta l.1 l'.1

def checkBioCapsValid (caps : List Rat) : Bool := caps.all (fun c => decide (0 ≤ c))

/-- Valid limits, one non-negative cap per position, valid lines, consistent duplicates. -/
def checkBioRationValid (lim : BioLimits) (caps : List Rat) (b : BioRation) : Bool :=
  checkBioLimitsValid lim && b.length == caps.length && checkBioCapsValid caps &&
  b.all (checkBioLineValid lim) && checkBioDuplicatesConsistent b

theorem checkBioRationValid_sound {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (h : checkBioRationValid lim caps b = true) :
    BioWeightsNonneg b ∧ (∀ l ∈ b, checkBioCommodityValid lim l.1 = true) ∧
    b.length = caps.length := by
  simp only [checkBioRationValid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨fun l hl => ?_, fun l hl => ?_, h.1.1.1.2⟩
  · have := h.1.2 l hl
    simp only [checkBioLineValid, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  · have := h.1.2 l hl
    simp only [checkBioLineValid, Bool.and_eq_true] at this
    exact this.2

/-- **Non-emptiness.** Every lot of a valid ration has a residual-closed composition in its slab,
    so the robust guarantees are never vacuous. -/
theorem checkBioRationValid_nonempty {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (h : checkBioRationValid lim caps b = true) :
    ∀ l ∈ b, ∃ c : Nat → Rat, l.1.toSlabBox.InSlab c := fun l hl =>
  exists_inSlab (checkBioCommodityValid_sound ((checkBioRationValid_sound h).2.1 l hl)).2.2.2

/-! ## Compliance -/

/-- Ration compliance of `b` (kg per person-day) realized by proximate lots `r` and trace
    concentrations `lys` (g/kg), `vitA` (µg/kg), `afl`, `don` (ppb): every lot passes the Layer-1
    quarantine, stock caps hold, and energy, protein / fat energy shares, lysine, vitamin A
    band, aggregate parent-DON exposure (Layer 2), average moisture (cleared form) and sugar hold.

    **Premise (Gate 3 `P8-10`).** The trace realizations are conjuncts, but the proximate lots
    `r` are **not** checked against the COA slab here: this standalone predicate assumes
    `RealizesBio b r` (or `RealizesBioBox b r`) externally. The end-to-end statements
    `BioSlabCompliant` / `BioBoxCompliant` quantify over every `r` with `RealizesBio` /
    `RealizesBioBox`, and `BioSlabLotCompliant` / `BioBoxLotCompliant` bundle the realization
    with this predicate (`bioSlabCompliant_iff_lot`, `bioBoxCompliant_iff_lot`).

    **Share semantics (Gate 3 `P8-07`).** The shares are stated in cleared form
    (`p · kcal ≤ 4000 · protein`, `f · kcal ≤ 9000 · fat`). They are true percentage ratios
    only when `0 < bRealSum bKcalK b r` (`bioCompliant_protShare_ge`, `bioCompliant_fatShare_ge`),
    which holds automatically when `0 < lim.minKcal`; a custom profile with `minKcal = 0` can make
    them vacuous. -/
def BioCompliant (lim : BioLimits) (caps : List Rat) (b : BioRation) (r : List BioComp)
    (lys vitA afl don : List Rat) : Prop :=
  BioWeightsNonneg b ∧ (∀ l ∈ b, checkBioCommodityValid lim l.1 = true) ∧
  b.length = caps.length ∧ (∀ j < caps.length, bWeightAt b j ≤ caps.getD j 0) ∧
  RealizesTr (·.lysine) b lys ∧ RealizesTr (·.vitA) b vitA ∧
  RealizesTr (·.aflatoxin) b afl ∧ RealizesTr (·.don) b don ∧
  lim.minRationKg ≤ bWeightSum b ∧ bWeightSum b ≤ lim.maxRationKg ∧
  lim.minKcal ≤ bRealSum bKcalK b r ∧
  lim.minProtShare * bRealSum bKcalK b r ≤ 4000 * bRealSum bProteinK b r ∧
  lim.minFatShare * bRealSum bKcalK b r ≤ 9000 * bRealSum bFatK b r ∧
  lim.minLysineG ≤ bTrSum b lys ∧
  lim.minVitAUg ≤ bTrSum b vitA ∧ bTrSum b vitA ≤ lim.maxVitAUg ∧
  bTrSum b don ≤ lim.maxDonUg ∧
  bRealSum bMoistureK b r ≤ lim.maxMoisture * bWeightSum b ∧
  bRoleSum .sugarStaple b ≤ lim.maxSugarKg

/-- Compliance for every residual-closed proximate realization and every admissible trace
    concentration. -/
def BioSlabCompliant (lim : BioLimits) (caps : List Rat) (b : BioRation) : Prop :=
  ∀ r lys vitA afl don, RealizesBio b r → RealizesTr (·.lysine) b lys →
    RealizesTr (·.vitA) b vitA → RealizesTr (·.aflatoxin) b afl → RealizesTr (·.don) b don →
    BioCompliant lim caps b r lys vitA afl don

/-- Compliance for every realization in the COA boxes, residual closure ignored. -/
def BioBoxCompliant (lim : BioLimits) (caps : List Rat) (b : BioRation) : Prop :=
  ∀ r lys vitA afl don, RealizesBioBox b r → RealizesTr (·.lysine) b lys →
    RealizesTr (·.vitA) b vitA → RealizesTr (·.aflatoxin) b afl → RealizesTr (·.don) b don →
    BioCompliant lim caps b r lys vitA afl don

/-- **Anti-blending (Layer 1).** Because every lot clears the per-lot aflatoxin quarantine, the
    blended ration's weighted-average aflatoxin is at most the per-lot limit (20 ppb): an
    adulterated lot can never be diluted into compliance, because it is rejected first. -/
theorem bioCompliant_avgAflatoxin_le {lim : BioLimits} {caps : List Rat} {b : BioRation}
    {r : List BioComp} {lys vitA afl don : List Rat}
    (h : BioCompliant lim caps b r lys vitA afl don) (hpos : 0 < bWeightSum b) :
    bTrSum b afl / bWeightSum b ≤ lim.maxLotAflatoxinPpb := by
  have hle := bTrSum_le_const (f := (·.aflatoxin)) (C := lim.maxLotAflatoxinPpb) b afl h.1
    h.2.2.2.2.2.2.1 (fun l hl => (checkBioCommodityValid_sound (h.2.1 l hl)).2.1)
  exact slab_div_le_of_le_mul hpos hle

/-- Average moisture `≤ maxMoisture` (the ratio form of the cleared moisture conjunct). -/
theorem bioCompliant_avgMoisture_le {lim : BioLimits} {caps : List Rat} {b : BioRation}
    {r : List BioComp} {lys vitA afl don : List Rat}
    (h : BioCompliant lim caps b r lys vitA afl don) (hpos : 0 < bWeightSum b) :
    bRealSum bMoistureK b r / bWeightSum b ≤ lim.maxMoisture :=
  slab_div_le_of_le_mul hpos h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ### Realized-lot compliance (Gate 3 `P8-10`) and ratio-form shares (Gate 3 `P8-07`) -/

/-- Residual-closed realized-lot compliance: the lots `r` lie in their COA slabs **and** the
    ration complies with them. -/
def BioSlabLotCompliant (lim : BioLimits) (caps : List Rat) (b : BioRation) (r : List BioComp)
    (lys vitA afl don : List Rat) : Prop :=
  RealizesBio b r ∧ BioCompliant lim caps b r lys vitA afl don

/-- Box realized-lot compliance (residual closure ignored). -/
def BioBoxLotCompliant (lim : BioLimits) (caps : List Rat) (b : BioRation) (r : List BioComp)
    (lys vitA afl don : List Rat) : Prop :=
  RealizesBioBox b r ∧ BioCompliant lim caps b r lys vitA afl don

/-- End-to-end slab compliance is exactly realized-lot compliance for every admissible lot. -/
theorem bioSlabCompliant_iff_lot (lim : BioLimits) (caps : List Rat) (b : BioRation) :
    BioSlabCompliant lim caps b ↔
      ∀ r lys vitA afl don, RealizesBio b r → RealizesTr (·.lysine) b lys →
        RealizesTr (·.vitA) b vitA → RealizesTr (·.aflatoxin) b afl → RealizesTr (·.don) b don →
        BioSlabLotCompliant lim caps b r lys vitA afl don :=
  ⟨fun h r lys vitA afl don hr hl hv ha hd => ⟨hr, h r lys vitA afl don hr hl hv ha hd⟩,
   fun h r lys vitA afl don hr hl hv ha hd => (h r lys vitA afl don hr hl hv ha hd).2⟩

/-- End-to-end box compliance is exactly realized-lot box compliance for every admissible lot. -/
theorem bioBoxCompliant_iff_lot (lim : BioLimits) (caps : List Rat) (b : BioRation) :
    BioBoxCompliant lim caps b ↔
      ∀ r lys vitA afl don, RealizesBioBox b r → RealizesTr (·.lysine) b lys →
        RealizesTr (·.vitA) b vitA → RealizesTr (·.aflatoxin) b afl → RealizesTr (·.don) b don →
        BioBoxLotCompliant lim caps b r lys vitA afl don :=
  ⟨fun h r lys vitA afl don hr hl hv ha hd => ⟨hr, h r lys vitA afl don hr hl hv ha hd⟩,
   fun h r lys vitA afl don hr hl hv ha hd => (h r lys vitA afl don hr hl hv ha hd).2⟩

/-- **Protein energy share as a ratio.** With positive total energy, a compliant ration's
    protein energy share `4000 · protein / kcal` is at least `minProtShare`. -/
theorem bioCompliant_protShare_ge {lim : BioLimits} {caps : List Rat} {b : BioRation}
    {r : List BioComp} {lys vitA afl don : List Rat}
    (h : BioCompliant lim caps b r lys vitA afl don) (hpos : 0 < bRealSum bKcalK b r) :
    lim.minProtShare ≤ (4000 * bRealSum bProteinK b r) / bRealSum bKcalK b r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hp, _⟩ := h
  exact slab_le_div_of_mul_le hpos hp

/-- **Fat energy share as a ratio.** With positive total energy, a compliant ration's fat
    energy share `9000 · fat / kcal` is at least `minFatShare`. -/
theorem bioCompliant_fatShare_ge {lim : BioLimits} {caps : List Rat} {b : BioRation}
    {r : List BioComp} {lys vitA afl don : List Rat}
    (h : BioCompliant lim caps b r lys vitA afl don) (hpos : 0 < bRealSum bKcalK b r) :
    lim.minFatShare ≤ (9000 * bRealSum bFatK b r) / bRealSum bKcalK b r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hf, _⟩ := h
  exact slab_le_div_of_mul_le hpos hf

/-- A compliant ration under a profile with `0 < minKcal` has positive total energy. -/
theorem bioCompliant_kcal_pos {lim : BioLimits} {caps : List Rat} {b : BioRation}
    {r : List BioComp} {lys vitA afl don : List Rat}
    (h : BioCompliant lim caps b r lys vitA afl don) (hk : 0 < lim.minKcal) :
    0 < bRealSum bKcalK b r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hkc, _⟩ := h
  grind

theorem bioCompliant_protShare_ge_of_minKcal {lim : BioLimits} {caps : List Rat} {b : BioRation}
    {r : List BioComp} {lys vitA afl don : List Rat}
    (h : BioCompliant lim caps b r lys vitA afl don) (hk : 0 < lim.minKcal) :
    lim.minProtShare ≤ (4000 * bRealSum bProteinK b r) / bRealSum bKcalK b r :=
  bioCompliant_protShare_ge h (bioCompliant_kcal_pos h hk)

theorem bioCompliant_fatShare_ge_of_minKcal {lim : BioLimits} {caps : List Rat} {b : BioRation}
    {r : List BioComp} {lys vitA afl don : List Rat}
    (h : BioCompliant lim caps b r lys vitA afl don) (hk : 0 < lim.minKcal) :
    lim.minFatShare ≤ (9000 * bRealSum bFatK b r) / bRealSum bKcalK b r :=
  bioCompliant_fatShare_ge h (bioCompliant_kcal_pos h hk)

/-! ## The canonical rows (`11 + n`; 18 for seven commodities) -/

def bioM (n : Nat) : Nat := 11 + n

/-- Row `i`: coefficient per (position, commodity) and right-hand side, `rhs ≤ Σ x_j a_j`.
    `U` / `L` are per-commodity upper / lower bounds of a linear functional (slab or box); trace
    rows use the COA trace bounds in both models. Row `11 + j` is the stock cap of position `j`. -/
def bioRowWith (U L : BioLinCoeff → BioCommodity → Rat) (lim : BioLimits) (caps : List Rat) :
    Nat → (Nat → BioCommodity → Rat) × Rat
  | 0 => (fun _ _ => -1, -lim.maxRationKg)
  | 1 => (fun _ _ => 1, lim.minRationKg)
  | 2 => (fun _ s => L bKcalK s, lim.minKcal)
  | 3 => (fun _ s => L (bProtShareK lim.minProtShare) s, 0)
  | 4 => (fun _ s => L (bFatShareK lim.minFatShare) s, 0)
  | 5 => (fun _ s => s.lysine.lo, lim.minLysineG)
  | 6 => (fun _ s => s.vitA.lo, lim.minVitAUg)
  | 7 => (fun _ s => -s.vitA.hi, -lim.maxVitAUg)
  | 8 => (fun _ s => -s.don.hi, -lim.maxDonUg)
  | 9 => (fun _ s => lim.maxMoisture - U bMoistureK s, 0)
  | 10 => (fun _ s => -bioRoleInd .sugarStaple s, -lim.maxSugarKg)
  | i + 11 => (fun j _ => if j = i then -1 else 0, -caps.getD i 0)

/-- Slab rows. -/
def bioRow (lim : BioLimits) (caps : List Rat) : Nat → (Nat → BioCommodity → Rat) × Rat :=
  bioRowWith BioLinCoeff.bSlabUpper BioLinCoeff.bSlabLower lim caps

/-- Independent-box rows. -/
def bioBoxRow (lim : BioLimits) (caps : List Rat) : Nat → (Nat → BioCommodity → Rat) × Rat :=
  bioRowWith BioLinCoeff.bBoxUpper BioLinCoeff.bBoxLower lim caps

def BioRowsHoldWith (row : Nat → (Nat → BioCommodity → Rat) × Rat) (b : BioRation) : Prop :=
  ∀ i < bioM b.length, (row i).2 ≤ bIdxSumFrom (row i).1 0 b

/-- Endpoint conditions: non-negative weights and every row. -/
def BioEndpointsWith (row : Nat → (Nat → BioCommodity → Rat) × Rat) (b : BioRation) : Prop :=
  BioWeightsNonneg b ∧ BioRowsHoldWith row b

def BioSlabEndpoints (lim : BioLimits) (caps : List Rat) (b : BioRation) : Prop :=
  BioEndpointsWith (bioRow lim caps) b

def BioBoxEndpoints (lim : BioLimits) (caps : List Rat) (b : BioRation) : Prop :=
  BioEndpointsWith (bioBoxRow lim caps) b

theorem bioCompliant_of_rows {U L : BioLinCoeff → BioCommodity → Rat} {lim : BioLimits}
    {caps : List Rat} {b : BioRation} {r : List BioComp} {lys vitA afl don : List Rat}
    (hw : BioWeightsNonneg b) (hv : ∀ l ∈ b, checkBioCommodityValid lim l.1 = true)
    (hlen : b.length = caps.length)
    (hlys : RealizesTr (·.lysine) b lys) (hva : RealizesTr (·.vitA) b vitA)
    (hafl : RealizesTr (·.aflatoxin) b afl) (hdon : RealizesTr (·.don) b don)
    (hU : ∀ k, bRealSum k b r ≤ bLinSum (U k) b) (hL : ∀ k, bLinSum (L k) b ≤ bRealSum k b r)
    (h : BioRowsHoldWith (bioRowWith U L lim caps) b) :
    BioCompliant lim caps b r lys vitA afl don := by
  have hm : ∀ i, i < 11 → i < bioM b.length := fun i hi => by unfold bioM; omega
  have r0 := h 0 (hm 0 (by decide)); have r1 := h 1 (hm 1 (by decide))
  have r2 := h 2 (hm 2 (by decide)); have r3 := h 3 (hm 3 (by decide))
  have r4 := h 4 (hm 4 (by decide)); have r5 := h 5 (hm 5 (by decide))
  have r6 := h 6 (hm 6 (by decide)); have r7 := h 7 (hm 7 (by decide))
  have r8 := h 8 (hm 8 (by decide)); have r9 := h 9 (hm 9 (by decide))
  have r10 := h 10 (hm 10 (by decide))
  simp only [bioRowWith, bIdxSumFrom_const, bLinSum_neg] at r0 r1 r2 r3 r4 r5
  simp only [bioRowWith, bIdxSumFrom_const, bLinSum_neg, bLinSum_sub_const, bWeightSum] at r6 r7 r8 r9 r10
  have k1 := hL bKcalK
  have p1 := hL (bProtShareK lim.minProtShare)
  have f1 := hL (bFatShareK lim.minFatShare)
  have m1 := hU bMoistureK
  rw [bRealSum_comb (bProtShareK_eval lim.minProtShare)] at p1
  rw [bRealSum_comb (bFatShareK_eval lim.minFatShare)] at f1
  have l1 := bTrSum_ge (·.lysine) b lys hw hlys
  have v1 := bTrSum_ge (·.vitA) b vitA hw hva
  have v2 := bTrSum_le (·.vitA) b vitA hw hva
  have d2 := bTrSum_le (·.don) b don hw hdon
  have hcaps : ∀ j < caps.length, bWeightAt b j ≤ caps.getD j 0 := by
    intro j hj
    have rc := h (j + 11) (by unfold bioM; omega)
    simp only [bioRowWith] at rc
    rw [bIdxSumFrom_delta] at rc
    simp only [Nat.zero_le, ite_true, Nat.sub_zero] at rc
    unfold bWeightAt; grind
  unfold BioCompliant bWeightSum bRoleSum
  refine ⟨hw, hv, hlen, hcaps, hlys, hva, hafl, hdon, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    grind

/-- **Slab robustness:** the endpoint conditions imply compliance for every residual-closed
    realization of every lot in its COA box and every admissible trace concentration. -/
theorem bioSlabRobust {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (hv : ∀ l ∈ b, checkBioCommodityValid lim l.1 = true) (hlen : b.length = caps.length)
    (h : BioSlabEndpoints lim caps b) : BioSlabCompliant lim caps b :=
  fun r _ _ _ _ hr hl hva haf hd =>
  bioCompliant_of_rows h.1 hv hlen hl hva haf hd
    (fun k => bRealSum_le_bLinSum (fun _ _ hc => bEval_le_slabUpper k hc) b r h.1 hr)
    (fun k => bLinSum_le_bRealSum (fun _ _ hc => bSlabLower_le_eval k hc) b r h.1 hr) h.2

/-- **Independent-box robustness** (comparison model). -/
theorem bioBoxRobust {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (hv : ∀ l ∈ b, checkBioCommodityValid lim l.1 = true) (hlen : b.length = caps.length)
    (h : BioBoxEndpoints lim caps b) : BioBoxCompliant lim caps b :=
  fun r _ _ _ _ hr hl hva haf hd =>
  bioCompliant_of_rows h.1 hv hlen hl hva haf hd
    (fun k => bRealSum_le_bLinSum (fun _ _ hc => bEval_le_boxUpper k hc) b r h.1 hr)
    (fun k => bLinSum_le_bRealSum (fun _ _ hc => bBoxLower_le_eval k hc) b r h.1 hr) h.2


/-! ## Checkers and verdicts -/

def checkBioRowsWith (row : Nat → (Nat → BioCommodity → Rat) × Rat) (b : BioRation) : Bool :=
  allLt (bioM b.length) (fun i => decide ((row i).2 ≤ bIdxSumFrom (row i).1 0 b))

theorem checkBioRowsWith_sound {row : Nat → (Nat → BioCommodity → Rat) × Rat} {b : BioRation}
    (h : checkBioRowsWith row b = true) : BioRowsHoldWith row b := by
  intro i hi
  have := allLt_sound h i hi
  simpa using this

def checkBioSlabRobust (lim : BioLimits) (caps : List Rat) (b : BioRation) : Bool :=
  checkBioRationValid lim caps b && checkBioRowsWith (bioRow lim caps) b

def checkBioBoxRobust (lim : BioLimits) (caps : List Rat) (b : BioRation) : Bool :=
  checkBioRationValid lim caps b && checkBioRowsWith (bioBoxRow lim caps) b

theorem checkBioSlabRobust_endpoints {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (h : checkBioSlabRobust lim caps b = true) : BioSlabEndpoints lim caps b := by
  simp only [checkBioSlabRobust, Bool.and_eq_true] at h
  exact ⟨(checkBioRationValid_sound h.1).1, checkBioRowsWith_sound h.2⟩

theorem checkBioSlabRobust_sound {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (h : checkBioSlabRobust lim caps b = true) : BioSlabCompliant lim caps b := by
  have hv := checkBioRationValid_sound (by simp only [checkBioSlabRobust, Bool.and_eq_true] at h; exact h.1)
  exact bioSlabRobust hv.2.1 hv.2.2 (checkBioSlabRobust_endpoints h)

theorem checkBioBoxRobust_sound {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (h : checkBioBoxRobust lim caps b = true) : BioBoxCompliant lim caps b := by
  simp only [checkBioBoxRobust, Bool.and_eq_true] at h
  have hv := checkBioRationValid_sound h.1
  exact bioBoxRobust hv.2.1 hv.2.2 ⟨hv.1, checkBioRowsWith_sound h.2⟩

def evaluateBio (lim : BioLimits) (caps : List Rat) (b : BioRation) : Verdict :=
  if checkBioRationValid lim caps b = false then .invalid
  else if checkBioSlabRobust lim caps b = true then .verified
  else .indeterminate

def evaluateBioBox (lim : BioLimits) (caps : List Rat) (b : BioRation) : Verdict :=
  if checkBioRationValid lim caps b = false then .invalid
  else if checkBioBoxRobust lim caps b = true then .verified
  else .indeterminate

theorem evaluateBio_verified_sound {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (h : evaluateBio lim caps b = .verified) : BioSlabCompliant lim caps b := by
  apply checkBioSlabRobust_sound
  unfold evaluateBio at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateBioBox_verified_sound {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (h : evaluateBioBox lim caps b = .verified) : BioBoxCompliant lim caps b := by
  apply checkBioBoxRobust_sound
  unfold evaluateBioBox at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateBio_ne_infeasible (lim : BioLimits) (caps : List Rat) (b : BioRation) :
    evaluateBio lim caps b ≠ .infeasible := by
  unfold evaluateBio
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

/-- Tier 2 benchmark check bound to the frozen `defaultBioLimits` and `baselineCaps`; the
    ration's commodities are the caller's (the frozen commodity binding is
    `checkFrozenBioDepotSheet` in the witness module). -/
def checkFrozenBioBenchmark (b : BioRation) : Bool :=
  checkBioSlabRobust defaultBioLimits baselineCaps b

/-- Verdict bound to `defaultBioLimits` and `baselineCaps`. -/
def evaluateFrozenBioBenchmark (b : BioRation) : Verdict := evaluateBio defaultBioLimits baselineCaps b

theorem checkFrozenBioBenchmark_sound (b : BioRation) :
    checkFrozenBioBenchmark b = true → BioSlabCompliant defaultBioLimits baselineCaps b :=
  fun h => checkBioSlabRobust_sound h

theorem evaluateFrozenBioBenchmark_verified_sound (b : BioRation) :
    evaluateFrozenBioBenchmark b = .verified → BioSlabCompliant defaultBioLimits baselineCaps b :=
  fun h => evaluateBio_verified_sound h

/-! ## Vector form -/

def bioRationOf : List BioCommodity → Vec → BioRation
  | [], _ => []
  | s :: ss, x => (s, x 0) :: bioRationOf ss (fun j => x (j + 1))

theorem bioRationOf_length : ∀ (ss : List BioCommodity) (x : Vec), (bioRationOf ss x).length = ss.length
  | [], _ => rfl
  | _ :: ss, x => by simp only [bioRationOf, List.length_cons]; rw [bioRationOf_length ss]

theorem bioRationOf_mem : ∀ {ss : List BioCommodity} {x : Vec} {l : BioCommodity × Rat},
    l ∈ bioRationOf ss x → l.1 ∈ ss
  | [], _, _, h => by simp [bioRationOf] at h
  | s :: ss, x, l, h => by
      simp only [bioRationOf, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (bioRationOf_mem h)

/-- Row `j` of a position-indexed coefficient, offset `k`. -/
def bRowOfFrom (g : Nat → BioCommodity → Rat) : Nat → List BioCommodity → Nat → Rat
  | _, [], _ => 0
  | k, s :: _, 0 => g k s
  | k, _ :: ss, j + 1 => bRowOfFrom g (k + 1) ss j

theorem bioDot_cons (n : Nat) (u v : Vec) :
    dot (n + 1) u v = u 0 * v 0 + dot n (fun j => u (j + 1)) (fun j => v (j + 1)) := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => rw [dot, ih]; simp only [dot]; grind

theorem bioDot_eq_vsum (n : Nat) (u v : Vec) : dot n u v = vsum n (fun j => u j * v j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, vsum]; rw [ih]

theorem bIdxSumFrom_rationOf (g : Nat → BioCommodity → Rat) :
    ∀ (k : Nat) (ss : List BioCommodity) (x : Vec),
      bIdxSumFrom g k (bioRationOf ss x) = dot ss.length (bRowOfFrom g k ss) x
  | _, [], _ => rfl
  | k, s :: ss, x => by
      rw [List.length_cons, bioDot_cons]
      simp only [bioRationOf, bIdxSumFrom, bRowOfFrom]
      rw [bIdxSumFrom_rationOf g (k + 1) ss]
      grind

theorem bioWeightsNonneg_rationOf :
    ∀ (ss : List BioCommodity) (x : Vec), (∀ j < ss.length, 0 ≤ x j) →
      BioWeightsNonneg (bioRationOf ss x)
  | [], _, _ => fun l hl => by simp [bioRationOf] at hl
  | s :: ss, x, hx => by
      intro l hl
      simp only [bioRationOf, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact hx 0 (by simp)
      · exact bioWeightsNonneg_rationOf ss _ (fun j hj => hx (j + 1) (by simp; omega)) l hl

theorem nonneg_of_bioWeightsNonneg :
    ∀ (ss : List BioCommodity) (x : Vec), BioWeightsNonneg (bioRationOf ss x) →
      ∀ j < ss.length, 0 ≤ x j
  | [], _, _, _, hj => absurd hj (by simp)
  | s :: _, x, hw, 0, _ => hw (s, x 0) (by simp [bioRationOf])
  | _ :: ss, x, hw, j + 1, hj =>
      nonneg_of_bioWeightsNonneg ss (fun j => x (j + 1))
        (fun l hl => hw l (by simp [bioRationOf, hl])) j (by simp at hj; omega)

/-! ## Canonical LPs and bridges -/

/-- LP data `min c·x, A x ≥ b, x ≥ 0` (a local copy, so this module needs no other LP type). -/
structure BioLP where
  m : Nat
  n : Nat
  A : Mat
  b : Vec
  c : Vec

def buildBioLPWith (row : Nat → (Nat → BioCommodity → Rat) × Rat) (cost : BioCommodity → Rat)
    (ss : List BioCommodity) : BioLP :=
  ⟨bioM ss.length, ss.length, fun i j => bRowOfFrom (row i).1 0 ss j, fun i => (row i).2,
   bRowOfFrom (fun _ s => cost s) 0 ss⟩

/-- **Canonical slab LP** (min cost; 18 rows for seven commodities). -/
def buildBioSlabLP (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity) : BioLP :=
  buildBioLPWith (bioRow lim caps) (·.costPerKg) ss

/-- **Independent-box LP** (comparison model). -/
def buildBioBoxLP (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity) : BioLP :=
  buildBioLPWith (bioBoxRow lim caps) (·.costPerKg) ss

/-- **Minimum airlift mass LP**: the slab rows with unit objective (kg per person-day). -/
def buildBioMassLP (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity) : BioLP :=
  buildBioLPWith (bioRow lim caps) (fun _ => 1) ss

def bioLpObj (cost : BioCommodity → Rat) (ss : List BioCommodity) (x : Vec) : Rat :=
  dot ss.length (bRowOfFrom (fun _ s => cost s) 0 ss) x

theorem mulVec_buildBioLPWith (row : Nat → (Nat → BioCommodity → Rat) × Rat)
    (cost : BioCommodity → Rat) (ss : List BioCommodity) (x : Vec) (i : Nat) :
    mulVec (buildBioLPWith row cost ss).A (buildBioLPWith row cost ss).n x i =
      bIdxSumFrom (row i).1 0 (bioRationOf ss x) := by
  rw [bIdxSumFrom_rationOf]; rfl

theorem bioLPWith_feasible_endpoints {row : Nat → (Nat → BioCommodity → Rat) × Rat}
    {cost : BioCommodity → Rat} {ss : List BioCommodity} {x : Vec}
    (hx : ∀ j < (buildBioLPWith row cost ss).n, 0 ≤ x j)
    (hAx : ∀ i < (buildBioLPWith row cost ss).m, (buildBioLPWith row cost ss).b i ≤
      mulVec (buildBioLPWith row cost ss).A (buildBioLPWith row cost ss).n x i) :
    BioEndpointsWith row (bioRationOf ss x) :=
  ⟨bioWeightsNonneg_rationOf ss x hx, fun i hi => by
    rw [bioRationOf_length] at hi
    have := hAx i hi; rw [mulVec_buildBioLPWith] at this; exact this⟩

theorem bioLPWith_of_endpoints {row : Nat → (Nat → BioCommodity → Rat) × Rat}
    {cost : BioCommodity → Rat} {ss : List BioCommodity} {x : Vec}
    (h : BioEndpointsWith row (bioRationOf ss x)) :
    (∀ j < (buildBioLPWith row cost ss).n, 0 ≤ x j) ∧
    ∀ i < (buildBioLPWith row cost ss).m, (buildBioLPWith row cost ss).b i ≤
      mulVec (buildBioLPWith row cost ss).A (buildBioLPWith row cost ss).n x i :=
  ⟨nonneg_of_bioWeightsNonneg ss x h.1, fun i hi => by
    rw [mulVec_buildBioLPWith]
    exact h.2 i (by rw [bioRationOf_length]; exact hi)⟩

theorem bioLPWith_farkas_sound {row : Nat → (Nat → BioCommodity → Rat) × Rat}
    {cost : BioCommodity → Rat} {ss : List BioCommodity} {cert : FarkasCert}
    (h : checkFarkasIneq (buildBioLPWith row cost ss).m (buildBioLPWith row cost ss).n
      (buildBioLPWith row cost ss).A (buildBioLPWith row cost ss).b cert = true) :
    ∀ x : Vec, ¬ BioEndpointsWith row (bioRationOf ss x) := fun x hE =>
  checkFarkasIneq_sound h ⟨x, bioLPWith_of_endpoints (cost := cost) hE⟩

/-- Slab LP feasibility gives the slab endpoint conditions. -/
theorem bioSlabLP_feasible_endpoints {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {x : Vec} (hx : ∀ j < (buildBioSlabLP lim caps ss).n, 0 ≤ x j)
    (hAx : ∀ i < (buildBioSlabLP lim caps ss).m, (buildBioSlabLP lim caps ss).b i ≤
      mulVec (buildBioSlabLP lim caps ss).A (buildBioSlabLP lim caps ss).n x i) :
    BioSlabEndpoints lim caps (bioRationOf ss x) :=
  bioLPWith_feasible_endpoints hx hAx

/-- The slab endpoint conditions give slab LP feasibility (converse bridge). -/
theorem bioSlabLP_of_endpoints {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {x : Vec} (h : BioSlabEndpoints lim caps (bioRationOf ss x)) :
    (∀ j < (buildBioSlabLP lim caps ss).n, 0 ≤ x j) ∧
    ∀ i < (buildBioSlabLP lim caps ss).m, (buildBioSlabLP lim caps ss).b i ≤
      mulVec (buildBioSlabLP lim caps ss).A (buildBioSlabLP lim caps ss).n x i :=
  bioLPWith_of_endpoints h

theorem bioSlabLP_farkas_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {cert : FarkasCert}
    (h : checkFarkasIneq (buildBioSlabLP lim caps ss).m (buildBioSlabLP lim caps ss).n
      (buildBioSlabLP lim caps ss).A (buildBioSlabLP lim caps ss).b cert = true) :
    ∀ x : Vec, ¬ BioSlabEndpoints lim caps (bioRationOf ss x) :=
  bioLPWith_farkas_sound h

theorem bioBoxLP_feasible_endpoints {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {x : Vec} (hx : ∀ j < (buildBioBoxLP lim caps ss).n, 0 ≤ x j)
    (hAx : ∀ i < (buildBioBoxLP lim caps ss).m, (buildBioBoxLP lim caps ss).b i ≤
      mulVec (buildBioBoxLP lim caps ss).A (buildBioBoxLP lim caps ss).n x i) :
    BioBoxEndpoints lim caps (bioRationOf ss x) :=
  bioLPWith_feasible_endpoints hx hAx

theorem bioBoxLP_of_endpoints {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {x : Vec} (h : BioBoxEndpoints lim caps (bioRationOf ss x)) :
    (∀ j < (buildBioBoxLP lim caps ss).n, 0 ≤ x j) ∧
    ∀ i < (buildBioBoxLP lim caps ss).m, (buildBioBoxLP lim caps ss).b i ≤
      mulVec (buildBioBoxLP lim caps ss).A (buildBioBoxLP lim caps ss).n x i :=
  bioLPWith_of_endpoints h

theorem bioBoxLP_farkas_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {cert : FarkasCert}
    (h : checkFarkasIneq (buildBioBoxLP lim caps ss).m (buildBioBoxLP lim caps ss).n
      (buildBioBoxLP lim caps ss).A (buildBioBoxLP lim caps ss).b cert = true) :
    ∀ x : Vec, ¬ BioBoxEndpoints lim caps (bioRationOf ss x) :=
  bioLPWith_farkas_sound h

theorem bioPrimalObj_of_check {m n : Nat} {A : Mat} {b c : Vec} {cert : PrimalDualCert}
    (h : checkPrimalDual m n A b c cert = true) :
    cert.primalObj = dot n c (Vec.ofList cert.primal) := by
  simp only [checkPrimalDual, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

def checkBioLPOptimalWith (lim : BioLimits) (caps : List Rat)
    (row : Nat → (Nat → BioCommodity → Rat) × Rat) (cost : BioCommodity → Rat)
    (ss : List BioCommodity) (cert : PrimalDualCert) : Bool :=
  let lp := buildBioLPWith row cost ss
  checkBioRationValid lim caps (bioRationOf ss (Vec.ofList cert.primal)) &&
    checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkBioLPOptimalWith_sound {lim : BioLimits} {caps : List Rat}
    {row : Nat → (Nat → BioCommodity → Rat) × Rat} {cost : BioCommodity → Rat}
    {ss : List BioCommodity} {cert : PrimalDualCert}
    (h : checkBioLPOptimalWith lim caps row cost ss cert = true) :
    checkBioRationValid lim caps (bioRationOf ss (Vec.ofList cert.primal)) = true ∧
    BioEndpointsWith row (bioRationOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = bioLpObj cost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, BioEndpointsWith row (bioRationOf ss x') →
      bioLpObj cost ss (Vec.ofList cert.primal) ≤ bioLpObj cost ss x' + cert.epsilon := by
  simp only [checkBioLPOptimalWith, Bool.and_eq_true] at h
  have hs := checkPrimalDual_sound h.2
  refine ⟨h.1, bioLPWith_feasible_endpoints hs.1 hs.2.1, bioPrimalObj_of_check h.2, ?_⟩
  intro x' hE'
  have hf := bioLPWith_of_endpoints (cost := cost) hE'
  exact hs.2.2 x' hf.1 hf.2

def checkBioSlabOptimal (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (cert : PrimalDualCert) : Bool :=
  checkBioLPOptimalWith lim caps (bioRow lim caps) (·.costPerKg) ss cert

def checkBioBoxOptimal (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (cert : PrimalDualCert) : Bool :=
  checkBioLPOptimalWith lim caps (bioBoxRow lim caps) (·.costPerKg) ss cert

/-- Minimum airlift mass over the slab-feasible rations. -/
def checkBioMassOptimal (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (cert : PrimalDualCert) : Bool :=
  checkBioLPOptimalWith lim caps (bioRow lim caps) (fun _ => 1) ss cert

theorem checkBioSlabOptimal_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {cert : PrimalDualCert} (h : checkBioSlabOptimal lim caps ss cert = true) :
    BioSlabCompliant lim caps (bioRationOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, BioSlabEndpoints lim caps (bioRationOf ss x') →
      bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ≤
        bioLpObj (·.costPerKg) ss x' + cert.epsilon :=
  have hs := checkBioLPOptimalWith_sound h
  have hv := checkBioRationValid_sound hs.1
  ⟨bioSlabRobust hv.2.1 hv.2.2 hs.2.1, hs.2.2.1, hs.2.2.2⟩

theorem checkBioBoxOptimal_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {cert : PrimalDualCert} (h : checkBioBoxOptimal lim caps ss cert = true) :
    BioBoxCompliant lim caps (bioRationOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, BioBoxEndpoints lim caps (bioRationOf ss x') →
      bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ≤
        bioLpObj (·.costPerKg) ss x' + cert.epsilon :=
  have hs := checkBioLPOptimalWith_sound h
  have hv := checkBioRationValid_sound hs.1
  ⟨bioBoxRobust hv.2.1 hv.2.2 hs.2.1, hs.2.2.1, hs.2.2.2⟩

theorem checkBioMassOptimal_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {cert : PrimalDualCert} (h : checkBioMassOptimal lim caps ss cert = true) :
    BioSlabCompliant lim caps (bioRationOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = bioLpObj (fun _ => 1) ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, BioSlabEndpoints lim caps (bioRationOf ss x') →
      bioLpObj (fun _ => 1) ss (Vec.ofList cert.primal) ≤
        bioLpObj (fun _ => 1) ss x' + cert.epsilon :=
  have hs := checkBioLPOptimalWith_sound h
  have hv := checkBioRationValid_sound hs.1
  ⟨bioSlabRobust hv.2.1 hv.2.2 hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-! ## Verdict with Farkas (length-guarded on both `xs` and `caps` from day 1) -/

def evaluateBioWithFarkas (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (xs : List Rat) (ray : FarkasCert) : Verdict :=
  if xs.length != ss.length || caps.length != ss.length then .invalid
  else
    match evaluateBio lim caps (bioRationOf ss (Vec.ofList xs)) with
    | .indeterminate =>
        if checkFarkasIneq (buildBioSlabLP lim caps ss).m (buildBioSlabLP lim caps ss).n
            (buildBioSlabLP lim caps ss).A (buildBioSlabLP lim caps ss).b ray then .infeasible
        else .indeterminate
    | v => v

theorem evaluateBioWithFarkas_length_mismatch (lim : BioLimits) (caps : List Rat)
    (ss : List BioCommodity) (xs : List Rat) (ray : FarkasCert)
    (hlen : xs.length ≠ ss.length ∨ caps.length ≠ ss.length) :
    evaluateBioWithFarkas lim caps ss xs ray = .invalid := by
  unfold evaluateBioWithFarkas
  rcases hlen with h | h <;> simp [h]

theorem evaluateBioWithFarkas_length {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateBioWithFarkas lim caps ss xs ray ≠ .invalid) :
    xs.length = ss.length ∧ caps.length = ss.length := by
  by_cases hx : xs.length = ss.length
  · by_cases hc : caps.length = ss.length
    · exact ⟨hx, hc⟩
    · exact absurd (evaluateBioWithFarkas_length_mismatch lim caps ss xs ray (Or.inr hc)) h
  · exact absurd (evaluateBioWithFarkas_length_mismatch lim caps ss xs ray (Or.inl hx)) h

theorem evaluateBioWithFarkas_infeasible_sound {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {xs : List Rat} {ray : FarkasCert}
    (h : evaluateBioWithFarkas lim caps ss xs ray = .infeasible) :
    (∀ x : Vec, ¬ BioSlabEndpoints lim caps (bioRationOf ss x)) ∧
    ∀ x : Vec, checkBioSlabRobust lim caps (bioRationOf ss x) = false := by
  have hF : checkFarkasIneq (buildBioSlabLP lim caps ss).m (buildBioSlabLP lim caps ss).n
      (buildBioSlabLP lim caps ss).A (buildBioSlabLP lim caps ss).b ray = true := by
    unfold evaluateBioWithFarkas at h
    split at h
    · cases h
    · split at h
      · split at h
        · assumption
        · cases h
      · exact absurd h (evaluateBio_ne_infeasible lim caps _)
  have hno := bioSlabLP_farkas_sound hF
  refine ⟨hno, fun x => ?_⟩
  cases hc : checkBioSlabRobust lim caps (bioRationOf ss x) with
  | false => rfl
  | true => exact absurd (checkBioSlabRobust_endpoints hc) (hno x)

theorem evaluateBioWithFarkas_verified_sound {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {xs : List Rat} {ray : FarkasCert}
    (h : evaluateBioWithFarkas lim caps ss xs ray = .verified) :
    BioSlabCompliant lim caps (bioRationOf ss (Vec.ofList xs)) := by
  apply evaluateBio_verified_sound
  unfold evaluateBioWithFarkas at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · assumption

/-! ## Price of Robustness -/

/-- Nominal lot: five nominal fractions and nominal trace concentrations. -/
structure BioNom where
  comp : BioComp
  lysine : Rat
  vitA : Rat
  aflatoxin : Rat
  don : Rat
  deriving Repr, DecidableEq

/-- Point-box commodity at its nominal composition (residual `1 - Σ comp`) and traces. -/
def nominalBioCommodity (s : BioCommodity) (n : BioNom) : BioCommodity :=
  { s with fat := ⟨n.comp.fat, n.comp.fat⟩, protein := ⟨n.comp.protein, n.comp.protein⟩,
           availCarb := ⟨n.comp.availCarb, n.comp.availCarb⟩,
           fiber := ⟨n.comp.fiber, n.comp.fiber⟩, moisture := ⟨n.comp.moisture, n.comp.moisture⟩,
           residual := ⟨1 - bioSum n.comp, 1 - bioSum n.comp⟩,
           lysine := ⟨n.lysine, n.lysine⟩, vitA := ⟨n.vitA, n.vitA⟩,
           aflatoxin := ⟨n.aflatoxin, n.aflatoxin⟩, don := ⟨n.don, n.don⟩ }

def nominalBioCommodities (ss : List BioCommodity) (noms : List BioNom) : List BioCommodity :=
  List.zipWith nominalBioCommodity ss noms

def checkInBioSlab (c : BioComp) (s : BioCommodity) : Bool := decide (c.InBioSlab s)

theorem checkInBioSlab_sound {c : BioComp} {s : BioCommodity}
    (h : checkInBioSlab c s = true) : c.InBioSlab s := of_decide_eq_true h

def bioInIv (v : Rat) (iv : Interval) : Bool := decide (iv.lo ≤ v) && decide (v ≤ iv.hi)

theorem bioInIv_sound {v : Rat} {iv : Interval} (h : bioInIv v iv = true) : inInterval v iv := by
  simp only [bioInIv, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

/-- Every nominal lot is residual-closed inside its COA box with all four traces in range. -/
def checkNominalBioInSlab : List BioCommodity → List BioNom → Bool
  | [], [] => true
  | s :: ss, n :: ns => checkInBioSlab n.comp s && bioInIv n.lysine s.lysine &&
      bioInIv n.vitA s.vitA && bioInIv n.aflatoxin s.aflatoxin && bioInIv n.don s.don &&
      checkNominalBioInSlab ss ns
  | _, _ => false

theorem checkNominalBioInSlab_realizes :
    ∀ {ss : List BioCommodity} {noms : List BioNom}, checkNominalBioInSlab ss noms = true →
      ∀ x : Vec, RealizesBio (bioRationOf ss x) (noms.map (·.comp)) ∧
        RealizesTr (·.lysine) (bioRationOf ss x) (noms.map (·.lysine)) ∧
        RealizesTr (·.vitA) (bioRationOf ss x) (noms.map (·.vitA)) ∧
        RealizesTr (·.aflatoxin) (bioRationOf ss x) (noms.map (·.aflatoxin)) ∧
        RealizesTr (·.don) (bioRationOf ss x) (noms.map (·.don))
  | [], [], _, _ => ⟨trivial, trivial, trivial, trivial, trivial⟩
  | [], _ :: _, h, _ => by simp [checkNominalBioInSlab] at h
  | _ :: _, [], h, _ => by simp [checkNominalBioInSlab] at h
  | s :: ss, n :: ns, h, x => by
      simp only [checkNominalBioInSlab, Bool.and_eq_true] at h
      have ih := checkNominalBioInSlab_realizes h.2 (fun j => x (j + 1))
      exact ⟨⟨checkInBioSlab_sound h.1.1.1.1.1, ih.1⟩, ⟨bioInIv_sound h.1.1.1.1.2, ih.2.1⟩,
        ⟨bioInIv_sound h.1.1.1.2, ih.2.2.1⟩, ⟨bioInIv_sound h.1.1.2, ih.2.2.2.1⟩,
        ⟨bioInIv_sound h.1.2, ih.2.2.2.2⟩⟩

/-- Slab Price of Robustness: nominals realizable, `ε = 0` on both certificates, robust optimum
    over the slab LP and nominal optimum over point-box nominal commodities (same caps). -/
def checkBioSlabPoR (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (noms : List BioNom) (rob nom : PrimalDualCert) : Bool :=
  checkNominalBioInSlab ss noms && decide (rob.epsilon = 0) && decide (nom.epsilon = 0) &&
  checkBioSlabOptimal lim caps ss rob && checkBioSlabOptimal lim caps (nominalBioCommodities ss noms) nom

theorem checkBioSlabPoR_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {noms : List BioNom} {rob nom : PrimalDualCert}
    (h : checkBioSlabPoR lim caps ss noms rob nom = true) :
    rob.epsilon = 0 ∧ nom.epsilon = 0 ∧
    BioSlabCompliant lim caps (bioRationOf ss (Vec.ofList rob.primal)) ∧
    rob.primalObj = bioLpObj (·.costPerKg) ss (Vec.ofList rob.primal) ∧
    (∀ x' : Vec, BioSlabEndpoints lim caps (bioRationOf ss x') →
      bioLpObj (·.costPerKg) ss (Vec.ofList rob.primal) ≤ bioLpObj (·.costPerKg) ss x') ∧
    nom.primalObj = bioLpObj (·.costPerKg) (nominalBioCommodities ss noms) (Vec.ofList nom.primal) ∧
    (∀ x' : Vec, BioSlabEndpoints lim caps (bioRationOf (nominalBioCommodities ss noms) x') →
      bioLpObj (·.costPerKg) (nominalBioCommodities ss noms) (Vec.ofList nom.primal) ≤
        bioLpObj (·.costPerKg) (nominalBioCommodities ss noms) x') := by
  simp only [checkBioSlabPoR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, her⟩, hen⟩, hr⟩, hn⟩ := h
  have sr := checkBioSlabOptimal_sound hr
  have sn := checkBioSlabOptimal_sound hn
  refine ⟨her, hen, sr.1, sr.2.1, ?_, sn.2.1, ?_⟩
  · intro x' hx'; have := sr.2.2 x' hx'; rw [her] at this; grind
  · intro x' hx'; have := sn.2.2 x' hx'; rw [hen] at this; grind


/-! ## 1,000-person-day depot batch -/

/-- Depot batch: person-days per batch `P` and per-position weighing tolerances `τ j`
    (kg/person-day, so a sheet mass `M j` kg is weighed within `± P τ j` kg). -/
structure BioDepotSpec where
  batchPersons : Rat
  taus : List Rat
  deriving Repr, DecidableEq

/-- 1,000-person-day batch (canonical order wheat, maize, pulse, oil, sugar, premix, resilient
    protein): `± 1 kg` sacks on the cereals and pulse, `± 0.2 kg` oil jerrycan, `± 0.02 kg`
    premix scoop, closed (`τ = 0`) sugar and microbial-protein chutes. -/
def defaultBioDepot : BioDepotSpec :=
  ⟨1000, [1/1000, 1/1000, 1/1000, 1/5000, 0, 1/50000, 0]⟩

def checkBioDepotValid (ss : List BioCommodity) (depot : BioDepotSpec) : Bool :=
  decide (0 < depot.batchPersons) && depot.taus.length == ss.length &&
  depot.taus.all (fun t => decide (0 ≤ t))

/-- Stock-level validity (independent of weights): valid limits, one non-negative cap per
    stock, every stock a valid lot, consistent duplicates. -/
def checkBioStocksValid (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity) : Bool :=
  checkBioLimitsValid lim && caps.length == ss.length && checkBioCapsValid caps &&
  ss.all (checkBioCommodityValid lim) && checkBioDuplicatesConsistent (ss.map (fun s => (s, 0)))

theorem checkBioStocksValid_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    (h : checkBioStocksValid lim caps ss = true) (x : Vec) :
    (∀ l ∈ bioRationOf ss x, checkBioCommodityValid lim l.1 = true) ∧
    (bioRationOf ss x).length = caps.length := by
  simp only [checkBioStocksValid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨fun l hl => h.1.2 l.1 (bioRationOf_mem hl), ?_⟩
  rw [bioRationOf_length]; exact h.1.1.1.2.symm

/-- **Box row bound.** A row whose worst corner over `[lo, hi]` clears `rhs` holds at every
    point of the box. -/
theorem bio_box_row_ge {n : Nat} {a lo hi x : Nat → Rat} {rhs : Rat}
    (hx : ∀ j < n, lo j ≤ x j ∧ x j ≤ hi j)
    (h : rhs ≤ vsum n (fun j => lowerTerm (a j) (lo j) (hi j))) :
    rhs ≤ vsum n (fun j => a j * x j) :=
  Rat.le_trans h (vsum_le (fun j hj => by
    unfold lowerTerm; exact ite_lower_le_mul (hx j hj).1 (hx j hj).2))

/-- Every slab row as a vector sum gives the slab endpoint conditions. -/
theorem bioSlabEndpoints_of_vsum {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {x : Vec} (hx : ∀ j < ss.length, 0 ≤ x j)
    (h : ∀ i < bioM ss.length, (bioRow lim caps i).2 ≤
      vsum ss.length (fun j => bRowOfFrom (bioRow lim caps i).1 0 ss j * x j)) :
    BioSlabEndpoints lim caps (bioRationOf ss x) :=
  bioSlabLP_feasible_endpoints hx (fun i hi => by
    simp only [buildBioSlabLP, buildBioLPWith, mulVec]
    rw [bioDot_eq_vsum]; exact h i hi)

/-! ### Scale LP -/

/-- `Σ_j |A_ij| τ_j` for slab row `i`. -/
def bioScaleShift (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity) (taus : List Rat)
    (i : Nat) : Rat :=
  vsum ss.length (fun j => qabs (bRowOfFrom (bioRow lim caps i).1 0 ss j) * Vec.ofList taus j)

/-- Cap row of a closed (`τ = 0`) position. -/
def bioClosedRow (taus : List Rat) (i : Nat) : Bool :=
  decide (11 ≤ i) && decide (Vec.ofList taus (i - 11) = 0)

/-- Scale right-hand side: `rhs + Σ |A_ij| τ_j`; a closed position's cap row is raised to `0`
    (forcing `x j = 0`) whenever that shifted value is not already positive. -/
def bioScaleRhs (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity) (taus : List Rat)
    (i : Nat) : Rat :=
  if bioClosedRow taus i &&
      decide ((bioRow lim caps i).2 + bioScaleShift lim caps ss taus i ≤ 0) then 0
  else (bioRow lim caps i).2 + bioScaleShift lim caps ss taus i

theorem bioScaleRhs_ge (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (taus : List Rat) (i : Nat) :
    (bioRow lim caps i).2 + bioScaleShift lim caps ss taus i ≤ bioScaleRhs lim caps ss taus i := by
  unfold bioScaleRhs
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · exact Rat.le_refl

/-- **Weighed depot LP** (per person-day): the slab rows with every right-hand side shifted by
    `Σ_j |A_ij| τ_j` and closed cap rows at `0`; cost objective. -/
def buildBioScaleLP (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (taus : List Rat) : BioLP :=
  ⟨bioM ss.length, ss.length, fun i j => bRowOfFrom (bioRow lim caps i).1 0 ss j,
   bioScaleRhs lim caps ss taus, bRowOfFrom (fun _ s => s.costPerKg) 0 ss⟩

/-- **Weighing soundness.** A target `x` feasible for the scale LP stays slab-compliant for
    every non-negative weighing `μ` with `|μ j - x j| ≤ τ j`. Free total mass: rows are absolute
    daily amounts, so no normalization is involved. -/
theorem bioScaleLP_feasible_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {taus : List Rat} {x : Vec} (hs : checkBioStocksValid lim caps ss = true)
    (hAx : ∀ i < bioM ss.length, (buildBioScaleLP lim caps ss taus).b i ≤
      mulVec (buildBioScaleLP lim caps ss taus).A ss.length x i) :
    ∀ μ : Vec, (∀ j < ss.length, 0 ≤ μ j ∧ x j - Vec.ofList taus j ≤ μ j ∧
        μ j ≤ x j + Vec.ofList taus j) →
      BioSlabCompliant lim caps (bioRationOf ss μ) := by
  intro μ hμ
  have hv := checkBioStocksValid_sound hs μ
  apply bioSlabRobust hv.1 hv.2
  apply bioSlabEndpoints_of_vsum (fun j hj => (hμ j hj).1)
  intro i hi
  have r := hAx i hi
  simp only [buildBioScaleLP, mulVec] at r
  rw [bioDot_eq_vsum] at r
  have hge := bioScaleRhs_ge lim caps ss taus i
  apply bio_box_row_ge (lo := fun j => x j - Vec.ofList taus j)
    (hi := fun j => x j + Vec.ofList taus j) (fun j hj => (hμ j hj).2)
  have e : vsum ss.length (fun j => lowerTerm (bRowOfFrom (bioRow lim caps i).1 0 ss j)
        (x j - Vec.ofList taus j) (x j + Vec.ofList taus j)) =
      vsum ss.length (fun j => bRowOfFrom (bioRow lim caps i).1 0 ss j * x j) -
        bioScaleShift lim caps ss taus i := by
    unfold bioScaleShift
    rw [← vsum_sub]; exact vsum_congr (fun j _ => lowerTerm_sym _ _ _)
  rw [e]; grind

/-- Scale optimum: valid stocks, valid depot spec and an optimal certificate for the scale LP. -/
def checkBioScaleOptimal (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (depot : BioDepotSpec) (cert : PrimalDualCert) : Bool :=
  let lp := buildBioScaleLP lim caps ss depot.taus
  checkBioStocksValid lim caps ss && checkBioDepotValid ss depot &&
    checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkBioScaleOptimal_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {depot : BioDepotSpec} {cert : PrimalDualCert}
    (h : checkBioScaleOptimal lim caps ss depot cert = true) :
    (∀ μ : Vec, (∀ j < ss.length, 0 ≤ μ j ∧
        Vec.ofList cert.primal j - Vec.ofList depot.taus j ≤ μ j ∧
        μ j ≤ Vec.ofList cert.primal j + Vec.ofList depot.taus j) →
      BioSlabCompliant lim caps (bioRationOf ss μ)) ∧
    cert.primalObj = bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, (∀ j < ss.length, 0 ≤ x' j) →
      (∀ i < bioM ss.length, (buildBioScaleLP lim caps ss depot.taus).b i ≤
        mulVec (buildBioScaleLP lim caps ss depot.taus).A ss.length x' i) →
      bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ≤
        bioLpObj (·.costPerKg) ss x' + cert.epsilon := by
  simp only [checkBioScaleOptimal, Bool.and_eq_true] at h
  obtain ⟨⟨hs, _⟩, hpd⟩ := h
  have hp := checkPrimalDual_sound hpd
  exact ⟨bioScaleLP_feasible_sound hs hp.2.1, bioPrimalObj_of_check hpd, hp.2.2⟩

/-! ### Batch sheets (kg per batch) -/

/-- Per-person lower / upper weighing bound `M j / P ∓ τ j`. -/
def bioDepotLo (depot : BioDepotSpec) (masses : List Rat) (j : Nat) : Rat :=
  Vec.ofList masses j / depot.batchPersons - Vec.ofList depot.taus j

def bioDepotHi (depot : BioDepotSpec) (masses : List Rat) (j : Nat) : Rat :=
  Vec.ofList masses j / depot.batchPersons + Vec.ofList depot.taus j

/-- Every slab row at its worst corner of the per-person weighing box. -/
def checkBioDepotRows (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  allLt (bioM ss.length) (fun i => decide ((bioRow lim caps i).2 ≤
    vsum ss.length (fun j => lowerTerm (bRowOfFrom (bioRow lim caps i).1 0 ss j)
      (bioDepotLo depot masses j) (bioDepotHi depot masses j))))

/-- Exact non-negative MassBox (`P5-03` closed): `P τ j ≤ M j` (every corner non-negative) and
    closed bins (`τ j = 0 → M j = 0`). -/
def checkBioMassBox (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  allLt ss.length (fun j =>
    decide (depot.batchPersons * Vec.ofList depot.taus j ≤ Vec.ofList masses j) &&
    (decide (Vec.ofList depot.taus j ≠ 0) || decide (Vec.ofList masses j = 0)))

/-- One mass per stock, valid stocks and depot spec, exact MassBox, positive batch total. -/
def checkBioDepotInputsValid (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  masses.length == ss.length && checkBioStocksValid lim caps ss && checkBioDepotValid ss depot &&
  checkBioMassBox ss depot masses && decide (0 < vsum ss.length (Vec.ofList masses))

/-- Batch check: valid inputs and every slab row at the worst weighing. -/
def checkBioDepotBatch (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  checkBioDepotInputsValid lim caps ss depot masses && checkBioDepotRows lim caps ss depot masses

def evaluateBioDepotBatch (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (depot : BioDepotSpec) (masses : List Rat) : Verdict :=
  if checkBioDepotInputsValid lim caps ss depot masses = false then .invalid
  else if checkBioDepotBatch lim caps ss depot masses then .verified
  else .indeterminate

theorem evaluateBioDepotBatch_length_mismatch (lim : BioLimits) (caps : List Rat)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat)
    (hlen : masses.length ≠ ss.length) :
    evaluateBioDepotBatch lim caps ss depot masses = .invalid := by
  unfold evaluateBioDepotBatch; simp [checkBioDepotInputsValid, hlen]

theorem evaluateBioDepotBatch_verified_sound {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : evaluateBioDepotBatch lim caps ss depot masses = .verified) :
    checkBioDepotBatch lim caps ss depot masses = true := by
  unfold evaluateBioDepotBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem bioOfList_nonneg {l : List Rat} (h : l.all (fun t => decide (0 ≤ t)) = true)
    (j : Nat) : 0 ≤ Vec.ofList l j := by
  simp only [Vec.ofList, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact Rat.le_refl
  | some v => exact h v (List.mem_of_getElem? hj)

/-- Dividing a `± P τ` kg weighing box by `P > 0` gives the `± τ` per-person box. -/
theorem bio_div_box {M m P τ : Rat} (hP : 0 < P) (h1 : M - P * τ ≤ m) (h2 : m ≤ M + P * τ) :
    M / P - τ ≤ m / P ∧ m / P ≤ M / P + τ := by
  have hinv : 0 ≤ P⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hP)
  have hc : P * P⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have a1 := Rat.mul_le_mul_of_nonneg_right h1 hinv
  have a2 := Rat.mul_le_mul_of_nonneg_right h2 hinv
  rw [Rat.div_def, Rat.div_def]
  constructor <;> grind

theorem bio_div_nonneg {M P τ : Rat} (hP : 0 < P) (h : P * τ ≤ M) : τ ≤ M / P := by
  have hinv : 0 ≤ P⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hP)
  have hc : P * P⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have a := Rat.mul_le_mul_of_nonneg_right h hinv
  rw [Rat.div_def]; grind

/-- **Depot batch soundness.** A passing sheet stays slab-compliant for every actual weighing
    `m j ∈ [M j - P τ j, M j + P τ j]` kg (per person-day ration `m j / P`), every
    residual-closed lot in its COA box and every admissible trace concentration. Every corner of
    the box is non-negative (`P τ j ≤ M j`), so the box is exactly the physical weighing set. -/
theorem checkBioDepotBatch_sound {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {depot : BioDepotSpec} {masses : List Rat}
    (h : checkBioDepotBatch lim caps ss depot masses = true) :
    ∀ m : Vec, (∀ j < ss.length,
        Vec.ofList masses j - depot.batchPersons * Vec.ofList depot.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + depot.batchPersons * Vec.ofList depot.taus j) →
      BioSlabCompliant lim caps (bioRationOf ss (fun j => m j / depot.batchPersons)) := by
  intro m hm
  simp only [checkBioDepotBatch, checkBioDepotInputsValid, checkBioDepotValid,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_, hs⟩, ⟨⟨hP, _⟩, hτ⟩⟩, hbox⟩, _⟩, hrows⟩ := h
  have hb : ∀ j < ss.length, bioDepotLo depot masses j ≤ m j / depot.batchPersons ∧
      m j / depot.batchPersons ≤ bioDepotHi depot masses j :=
    fun j hj => bio_div_box hP (hm j hj).1 (hm j hj).2
  have hv := checkBioStocksValid_sound hs (fun j => m j / depot.batchPersons)
  apply bioSlabRobust hv.1 hv.2
  apply bioSlabEndpoints_of_vsum
  · intro j hj
    have hj' := allLt_sound hbox j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    have := bio_div_nonneg hP hj'.1
    have := (hb j hj).1
    unfold bioDepotLo at this; grind
  · intro i hi
    have r := allLt_sound hrows i hi
    simp only [decide_eq_true_eq] at r
    exact bio_box_row_ge hb r

/-- **Non-vacuity.** A passing sheet lies in its own weighing box, every sheet mass is
    non-negative and the batch total is positive. -/
theorem checkBioDepotBatch_nonempty {lim : BioLimits} {caps : List Rat} {ss : List BioCommodity}
    {depot : BioDepotSpec} {masses : List Rat}
    (h : checkBioDepotBatch lim caps ss depot masses = true) :
    let M := Vec.ofList masses
    0 < vsum ss.length M ∧ ∀ j < ss.length, 0 ≤ M j ∧
      M j - depot.batchPersons * Vec.ofList depot.taus j ≤ M j ∧
      M j ≤ M j + depot.batchPersons * Vec.ofList depot.taus j := by
  intro M
  simp only [checkBioDepotBatch, checkBioDepotInputsValid, checkBioDepotValid,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, ⟨⟨hP, _⟩, hτ⟩⟩, hbox⟩, hpos⟩, _⟩ := h
  refine ⟨hpos, fun j hj => ?_⟩
  have hj' := allLt_sound hbox j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
  have h0 : 0 ≤ depot.batchPersons * Vec.ofList depot.taus j :=
    Rat.mul_nonneg (Rat.le_of_lt hP) (bioOfList_nonneg hτ j)
  exact ⟨by grind, by grind, by grind⟩

/-! ### Designated depot sheet on a 0.1 kg grid (Tier 2) -/

/-- Every mass is a multiple of `1 / gridDen` kg. -/
def checkBioOnGrid (gridDen : Nat) (masses : List Rat) : Bool :=
  masses.all (fun m => decide ((m * gridDen).den = 1))

def isDesignatedBioLimits (lim : BioLimits) : Bool := decide (lim = defaultBioLimits)

def isDesignatedBioDepot (depot : BioDepotSpec) : Bool := decide (depot = defaultBioDepot)

/-- Tier 2 binds the baseline stock caps (Shock / Rescue sheets are out of scope). -/
def isDesignatedBioCaps (caps : List Rat) : Bool := decide (caps = baselineCaps)

/-- The canonical bin assignment. -/
def canonicalBioRoles : List BioRole :=
  [.cerealWheat, .cerealMaize, .legumePulse, .oilFortified, .sugarStaple, .premixFortif,
   .resilientProtein]

def isCanonicalBioRoles (ss : List BioCommodity) : Bool :=
  decide (ss.map (·.role) = canonicalBioRoles)

def bioNodup : List (List Char) → Bool
  | [] => true
  | x :: xs => !xs.contains x && bioNodup xs

/-- Every trimmed name is non-blank and no two positions share a trimmed name. -/
def checkBioNamesTrimmedDistinct (ss : List BioCommodity) : Bool :=
  let ns := ss.map (fun s => bioTrimName s.name)
  ns.all (· != []) && bioNodup ns

theorem isDesignatedBioLimits_sound {lim : BioLimits} (h : isDesignatedBioLimits lim = true) :
    lim = defaultBioLimits := of_decide_eq_true h

theorem isDesignatedBioDepot_sound {depot : BioDepotSpec} (h : isDesignatedBioDepot depot = true) :
    depot = defaultBioDepot := of_decide_eq_true h

theorem isDesignatedBioCaps_sound {caps : List Rat} (h : isDesignatedBioCaps caps = true) :
    caps = baselineCaps := of_decide_eq_true h

theorem isCanonicalBioRoles_length {ss : List BioCommodity}
    (h : isCanonicalBioRoles ss = true) : ss.length = 7 := by
  have h' := congrArg List.length (of_decide_eq_true h)
  simpa [canonicalBioRoles] using h'

theorem defaultBioDepot_values :
    defaultBioDepot.batchPersons = 1000 ∧
    defaultBioDepot.taus = [1/1000, 1/1000, 1/1000, 1/5000, 0, 1/50000, 0] := ⟨rfl, rfl⟩

/-- Designated depot sheet: `defaultBioLimits`, `baselineCaps`, `defaultBioDepot`, the
    canonical role order, distinct non-blank trimmed names, the 0.1 kg grid and
    `checkBioDepotBatch`. -/
def checkDesignatedBioDepotBatch (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  isDesignatedBioLimits lim && isDesignatedBioCaps caps && isDesignatedBioDepot depot &&
  isCanonicalBioRoles ss && checkBioNamesTrimmedDistinct ss && checkBioOnGrid 10 masses &&
  checkBioDepotBatch lim caps ss depot masses

/-- `.invalid` whenever an input or any designation precondition fails. -/
def evaluateDesignatedBioDepotBatch (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (depot : BioDepotSpec) (masses : List Rat) : Verdict :=
  if !checkBioDepotInputsValid lim caps ss depot masses || !isDesignatedBioLimits lim ||
      !isDesignatedBioCaps caps || !isDesignatedBioDepot depot || !isCanonicalBioRoles ss ||
      !checkBioNamesTrimmedDistinct ss || !checkBioOnGrid 10 masses then .invalid
  else if checkDesignatedBioDepotBatch lim caps ss depot masses then .verified
  else .indeterminate

theorem evaluateDesignatedBioDepotBatch_length {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (hlen : masses.length ≠ ss.length) :
    evaluateDesignatedBioDepotBatch lim caps ss depot masses = .invalid := by
  unfold evaluateDesignatedBioDepotBatch; simp [checkBioDepotInputsValid, hlen]

theorem checkDesignatedBioDepotBatch_sound {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : checkDesignatedBioDepotBatch lim caps ss depot masses = true) :
    lim = defaultBioLimits ∧ caps = baselineCaps ∧ depot = defaultBioDepot ∧
    isCanonicalBioRoles ss = true ∧ ss.length = 7 ∧ checkBioNamesTrimmedDistinct ss = true ∧
    checkBioOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < ss.length,
        Vec.ofList masses j - depot.batchPersons * Vec.ofList depot.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + depot.batchPersons * Vec.ofList depot.taus j) →
      BioSlabCompliant lim caps (bioRationOf ss (fun j => m j / depot.batchPersons)) := by
  simp only [checkDesignatedBioDepotBatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hc⟩, hd⟩, hr⟩, hn⟩, hg⟩, hb⟩ := h
  exact ⟨isDesignatedBioLimits_sound hl, isDesignatedBioCaps_sound hc,
    isDesignatedBioDepot_sound hd, hr, isCanonicalBioRoles_length hr, hn, hg,
    checkBioDepotBatch_sound hb⟩

theorem checkDesignatedBioDepotBatch_length {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : checkDesignatedBioDepotBatch lim caps ss depot masses = true) :
    masses.length = ss.length := by
  simp only [checkDesignatedBioDepotBatch, checkBioDepotBatch, checkBioDepotInputsValid,
    Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.1.1.1.1.1

theorem evaluateDesignatedBioDepotBatch_verified_sound {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : evaluateDesignatedBioDepotBatch lim caps ss depot masses = .verified) :
    checkDesignatedBioDepotBatch lim caps ss depot masses = true := by
  unfold evaluateDesignatedBioDepotBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-! ## Sphere Handbook 2018 designated depot sheet (Tier 2; Gate 3 `P8-01`, Option C)

The same Tier 2 contract as `checkDesignatedBioDepotBatch`, bound to `sphere2018BioLimits`
(550 µg RAE vitamin A) instead of the historical `defaultBioLimits`. -/

def isDesignatedSphere2018Limits (lim : BioLimits) : Bool := decide (lim = sphere2018BioLimits)

theorem isDesignatedSphere2018Limits_sound {lim : BioLimits}
    (h : isDesignatedSphere2018Limits lim = true) : lim = sphere2018BioLimits := of_decide_eq_true h

/-- Designated Sphere 2018 depot sheet: `sphere2018BioLimits`, `baselineCaps`, `defaultBioDepot`,
    the canonical role order, distinct non-blank trimmed names, the 0.1 kg grid and
    `checkBioDepotBatch`. -/
def checkDesignatedSphere2018DepotBatch (lim : BioLimits) (caps : List Rat)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  isDesignatedSphere2018Limits lim && isDesignatedBioCaps caps && isDesignatedBioDepot depot &&
  isCanonicalBioRoles ss && checkBioNamesTrimmedDistinct ss && checkBioOnGrid 10 masses &&
  checkBioDepotBatch lim caps ss depot masses

/-- `.invalid` whenever an input or any designation precondition fails. -/
def evaluateDesignatedSphere2018DepotBatch (lim : BioLimits) (caps : List Rat)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Verdict :=
  if !checkBioDepotInputsValid lim caps ss depot masses || !isDesignatedSphere2018Limits lim ||
      !isDesignatedBioCaps caps || !isDesignatedBioDepot depot || !isCanonicalBioRoles ss ||
      !checkBioNamesTrimmedDistinct ss || !checkBioOnGrid 10 masses then .invalid
  else if checkDesignatedSphere2018DepotBatch lim caps ss depot masses then .verified
  else .indeterminate

theorem evaluateDesignatedSphere2018DepotBatch_length {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (hlen : masses.length ≠ ss.length) :
    evaluateDesignatedSphere2018DepotBatch lim caps ss depot masses = .invalid := by
  unfold evaluateDesignatedSphere2018DepotBatch; simp [checkBioDepotInputsValid, hlen]

theorem checkDesignatedSphere2018DepotBatch_sound {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : checkDesignatedSphere2018DepotBatch lim caps ss depot masses = true) :
    lim = sphere2018BioLimits ∧ caps = baselineCaps ∧ depot = defaultBioDepot ∧
    isCanonicalBioRoles ss = true ∧ ss.length = 7 ∧ checkBioNamesTrimmedDistinct ss = true ∧
    checkBioOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < ss.length,
        Vec.ofList masses j - depot.batchPersons * Vec.ofList depot.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + depot.batchPersons * Vec.ofList depot.taus j) →
      BioSlabCompliant lim caps (bioRationOf ss (fun j => m j / depot.batchPersons)) := by
  simp only [checkDesignatedSphere2018DepotBatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hc⟩, hd⟩, hr⟩, hn⟩, hg⟩, hb⟩ := h
  exact ⟨isDesignatedSphere2018Limits_sound hl, isDesignatedBioCaps_sound hc,
    isDesignatedBioDepot_sound hd, hr, isCanonicalBioRoles_length hr, hn, hg,
    checkBioDepotBatch_sound hb⟩

theorem checkDesignatedSphere2018DepotBatch_length {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : checkDesignatedSphere2018DepotBatch lim caps ss depot masses = true) :
    masses.length = ss.length := by
  simp only [checkDesignatedSphere2018DepotBatch, checkBioDepotBatch, checkBioDepotInputsValid,
    Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.1.1.1.1.1

theorem evaluateDesignatedSphere2018DepotBatch_verified_sound {lim : BioLimits}
    {caps : List Rat} {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : evaluateDesignatedSphere2018DepotBatch lim caps ss depot masses = .verified) :
    checkDesignatedSphere2018DepotBatch lim caps ss depot masses = true := by
  unfold evaluateDesignatedSphere2018DepotBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-! ## Deployable scale optimum (Gate 3 `P8-06`)

`checkBioScaleOptimal` certifies the continuous weighed optimum, whose closed-position cap rows
may force `x j = 0` while `τ j > 0` (an empty physical weighing set). `checkBioScaleDeployable`
adds the exact-domain conditions, and `checkBioScaleDeployable_implies_depot` turns a deployable
optimum into a passing depot sheet `P · x`. `buildBioScaleLP`, `bioScaleRhs` and
`checkBioScaleOptimal` are unchanged. -/

/-- `allLt n p` from a pointwise proof. -/
theorem bio_allLt_of {n : Nat} {p : Nat → Bool} (h : ∀ i < n, p i = true) : allLt n p = true := by
  simp only [allLt, List.all_eq_true, List.mem_range]; exact h

/-- Scale optimum that is deployable: optimal, positive total mass, `τ j ≤ x j` on every
    position, and `x j = 0` on every closed (`τ j = 0`) position. -/
def checkBioScaleDeployable (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity)
    (depot : BioDepotSpec) (cert : PrimalDualCert) : Bool :=
  checkBioScaleOptimal lim caps ss depot cert &&
    decide (0 < vsum ss.length (Vec.ofList cert.primal)) &&
    allLt ss.length (fun j => decide (Vec.ofList depot.taus j ≤ Vec.ofList cert.primal j) &&
      (decide (Vec.ofList depot.taus j ≠ 0) || decide (Vec.ofList cert.primal j = 0)))

/-- The depot sheet `P · x` (kg per batch) of a scale target, one mass per stock. -/
def bioScaleSheet (depot : BioDepotSpec) (n : Nat) (cert : PrimalDualCert) : List Rat :=
  (List.range n).map (fun j => depot.batchPersons * Vec.ofList cert.primal j)

theorem bioScaleSheet_length (depot : BioDepotSpec) (n : Nat) (cert : PrimalDualCert) :
    (bioScaleSheet depot n cert).length = n := by
  simp [bioScaleSheet]

theorem bioScaleSheet_get {depot : BioDepotSpec} {n j : Nat} {cert : PrimalDualCert}
    (hj : j < n) :
    Vec.ofList (bioScaleSheet depot n cert) j = depot.batchPersons * Vec.ofList cert.primal j := by
  simp [bioScaleSheet, Vec.ofList, hj]

theorem bio_mul_div_cancel {P x : Rat} (hP : 0 < P) : P * x / P = x := by
  have hc : P * P⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  rw [Rat.div_def]; grind

/-- **Deployability bridge.** A deployable scale optimum gives a depot sheet `P · x` that passes
    `checkBioDepotBatch`, so every physical weighing within `± P τ j` of `P · x j` is
    slab-compliant for each of the `P` rations. -/
theorem checkBioScaleDeployable_implies_depot {lim : BioLimits} {caps : List Rat}
    {ss : List BioCommodity} {depot : BioDepotSpec} {cert : PrimalDualCert}
    (h : checkBioScaleDeployable lim caps ss depot cert = true) :
    checkBioDepotBatch lim caps ss depot (bioScaleSheet depot ss.length cert) = true ∧
    ∀ m : Vec, (∀ j < ss.length,
        depot.batchPersons * Vec.ofList cert.primal j -
            depot.batchPersons * Vec.ofList depot.taus j ≤ m j ∧
        m j ≤ depot.batchPersons * Vec.ofList cert.primal j +
            depot.batchPersons * Vec.ofList depot.taus j) →
      BioSlabCompliant lim caps (bioRationOf ss (fun j => m j / depot.batchPersons)) := by
  simp only [checkBioScaleDeployable, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hopt, hsum⟩, hdom⟩ := h
  simp only [checkBioScaleOptimal, Bool.and_eq_true] at hopt
  obtain ⟨⟨hs, hd⟩, hpd⟩ := hopt
  have hd' := hd
  simp only [checkBioDepotValid, Bool.and_eq_true, decide_eq_true_eq] at hd'
  have hP : 0 < depot.batchPersons := hd'.1.1
  have hp := checkPrimalDual_sound hpd
  have hx : ∀ j < ss.length,
      Vec.ofList (bioScaleSheet depot ss.length cert) j / depot.batchPersons =
        Vec.ofList cert.primal j := fun j hj => by
    rw [bioScaleSheet_get hj]; exact bio_mul_div_cancel hP
  have hbox : checkBioMassBox ss depot (bioScaleSheet depot ss.length cert) = true := by
    unfold checkBioMassBox
    apply bio_allLt_of
    intro j hj
    have hdj := allLt_sound hdom j hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdj ⊢
    rw [bioScaleSheet_get hj]
    refine ⟨Rat.mul_le_mul_of_nonneg_left hdj.1 (Rat.le_of_lt hP), ?_⟩
    rcases hdj.2 with h0 | h0
    · exact Or.inl h0
    · right; rw [h0]; grind
  have hpos : 0 < vsum ss.length (Vec.ofList (bioScaleSheet depot ss.length cert)) := by
    have e : vsum ss.length (Vec.ofList (bioScaleSheet depot ss.length cert)) =
        depot.batchPersons * vsum ss.length (Vec.ofList cert.primal) := by
      rw [← vsum_smul]; exact vsum_congr (fun j hj => bioScaleSheet_get hj)
    rw [e]; exact Rat.mul_pos hP hsum
  have hrows : checkBioDepotRows lim caps ss depot (bioScaleSheet depot ss.length cert) = true := by
    unfold checkBioDepotRows
    apply bio_allLt_of
    intro i hi
    simp only [decide_eq_true_eq]
    have r := hp.2.1 i hi
    simp only [buildBioScaleLP, mulVec] at r
    rw [bioDot_eq_vsum] at r
    have hge := bioScaleRhs_ge lim caps ss depot.taus i
    have e : vsum ss.length (fun j => lowerTerm (bRowOfFrom (bioRow lim caps i).1 0 ss j)
          (bioDepotLo depot (bioScaleSheet depot ss.length cert) j)
          (bioDepotHi depot (bioScaleSheet depot ss.length cert) j)) =
        vsum ss.length (fun j => bRowOfFrom (bioRow lim caps i).1 0 ss j * Vec.ofList cert.primal j) -
          bioScaleShift lim caps ss depot.taus i := by
      unfold bioScaleShift
      rw [← vsum_sub]
      apply vsum_congr
      intro j hj
      simp only [bioDepotLo, bioDepotHi]
      rw [hx j hj]
      exact lowerTerm_sym _ _ _
    rw [e]; grind
  have hb : checkBioDepotBatch lim caps ss depot (bioScaleSheet depot ss.length cert) = true := by
    simp only [checkBioDepotBatch, checkBioDepotInputsValid, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨bioScaleSheet_length depot ss.length cert, hs⟩, hd⟩, hbox⟩, hpos⟩, hrows⟩
  refine ⟨hb, fun m hm => checkBioDepotBatch_sound hb m (fun j hj => ?_)⟩
  rw [bioScaleSheet_get hj]; exact hm j hj

/-! ## Designated supply scenario (Tier 2; Gate 3 `P8-05`)

The generic `evaluateBio` binds caps by position only, so a duplicated or permuted commodity
list can borrow another commodity's stock cap. The designated scenario check requires the
canonical seven-role order and distinct non-blank trimmed names, which ties each cap position to
its commodity role. Limits and caps stay caller-supplied here; the frozen wrappers in the
generated Phase 8 witness module bind `Lbio`, `stocks7` and the named scenario caps. -/

def checkDesignatedBioScenario (lim : BioLimits) (caps : List Rat) (b : BioRation) : Bool :=
  checkBioRationValid lim caps b && isCanonicalBioRoles (b.map (·.1)) &&
    checkBioNamesTrimmedDistinct (b.map (·.1)) && checkBioSlabRobust lim caps b

/-- `.invalid` when the ration is invalid, the roles are not canonical or the trimmed names are
    blank or repeated. -/
def evaluateDesignatedBioScenario (lim : BioLimits) (caps : List Rat) (b : BioRation) : Verdict :=
  if !checkBioRationValid lim caps b || !isCanonicalBioRoles (b.map (·.1)) ||
      !checkBioNamesTrimmedDistinct (b.map (·.1)) then .invalid
  else if checkDesignatedBioScenario lim caps b then .verified
  else .indeterminate

theorem checkDesignatedBioScenario_sound {lim : BioLimits} {caps : List Rat} {b : BioRation}
    (h : checkDesignatedBioScenario lim caps b = true) :
    isCanonicalBioRoles (b.map (·.1)) = true ∧ b.length = 7 ∧
    checkBioNamesTrimmedDistinct (b.map (·.1)) = true ∧ BioSlabCompliant lim caps b := by
  simp only [checkDesignatedBioScenario, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, hr⟩, hn⟩, hs⟩ := h
  refine ⟨hr, ?_, hn, checkBioSlabRobust_sound hs⟩
  have := isCanonicalBioRoles_length hr
  simpa using this

theorem evaluateDesignatedBioScenario_verified_sound {lim : BioLimits} {caps : List Rat}
    {b : BioRation} (h : evaluateDesignatedBioScenario lim caps b = .verified) :
    checkDesignatedBioScenario lim caps b = true := by
  unfold evaluateDesignatedBioScenario at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

end RobustFormulation
