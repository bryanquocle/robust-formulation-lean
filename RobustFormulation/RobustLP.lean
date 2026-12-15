import RobustFormulation.Checker

/-!
# Canonical robust LP and its bridge to `RobustEndpoints` (SPEC.md §3.4, Phase 3)

`buildRobustLP lim ings` builds, in exact `Rat` arithmetic, the LP
`min cᵀx  s.t.  A x ≥ b,  x ≥ 0` whose feasible points are exactly the weight vectors `x`
for which the blend `blendOf ings x` meets `RobustEndpoints lim`. Certificates from an
external solver are only ever checked against this canonical matrix, never against a
caller-supplied one, so a tampered matrix cannot certify anything about `ings`.
-/

namespace RobustFormulation

/-! ## Blends from weight vectors and per-ingredient rows -/

/-- Pair ingredient `j` with weight `x j` (the zip of `ings` with `x`). -/
def blendOf : List IngredientBox → Vec → Blend
  | [], _ => []
  | ing :: ings, x => (ing, x 0) :: blendOf ings (fun j => x (j + 1))

/-- Row vector whose entry `j` is `g` applied to ingredient `j` (zero past the end). -/
def rowOf (g : IngredientBox → Rat) : List IngredientBox → Nat → Rat
  | [], _ => 0
  | ing :: _, 0 => g ing
  | _ :: ings, j + 1 => rowOf g ings j

/-- `∑ x · g(ingredient)` over a blend. -/
def linSum (g : IngredientBox → Rat) : Blend → Rat
  | [] => 0
  | (ing, x) :: ls => x * g ing + linSum g ls

theorem linSum_add (f g : IngredientBox → Rat) (b : Blend) :
    linSum (fun ing => f ing + g ing) b = linSum f b + linSum g b := by
  induction b with
  | nil => simp only [linSum]; grind
  | cons l ls ih => obtain ⟨ing, x⟩ := l; simp only [linSum]; rw [ih]; grind

theorem linSum_neg (f : IngredientBox → Rat) (b : Blend) :
    linSum (fun ing => -f ing) b = -linSum f b := by
  induction b with
  | nil => simp only [linSum]; grind
  | cons l ls ih => obtain ⟨ing, x⟩ := l; simp only [linSum]; rw [ih]; grind

theorem linSum_smul (k : Rat) (f : IngredientBox → Rat) (b : Blend) :
    linSum (fun ing => k * f ing) b = k * linSum f b := by
  induction b with
  | nil => simp only [linSum]; grind
  | cons l ls ih => obtain ⟨ing, x⟩ := l; simp only [linSum]; rw [ih]; grind

/-- Indicator of an ingredient role. -/
def roleInd (r : IngredientRole) (ing : IngredientBox) : Rat := if ing.role = r then 1 else 0

theorem roleSum_eq_linSum (r : IngredientRole) (b : Blend) :
    roleSum r b = linSum (roleInd r) b := by
  induction b with
  | nil => rfl
  | cons l ls ih =>
      obtain ⟨ing, x⟩ := l
      simp only [roleSum, linSum, roleInd]; rw [ih]
      by_cases h : ing.role = r <;> simp [h] <;> grind

theorem weightSum_eq_linSum (b : Blend) : weightSum b = linSum (fun _ => 1) b := by
  induction b with
  | nil => rfl
  | cons l ls ih => obtain ⟨ing, x⟩ := l; simp only [weightSum, linSum]; rw [ih]; grind

theorem upperSum_eq_linSum (κ : IngredientBox → LinCoeff) (b : Blend) :
    upperSum κ b = linSum (fun ing => (κ ing).upper ing) b := by
  induction b with
  | nil => rfl
  | cons l ls ih => obtain ⟨ing, x⟩ := l; simp only [upperSum, linSum]; rw [ih]

theorem lowerSum_eq_linSum (κ : IngredientBox → LinCoeff) (b : Blend) :
    lowerSum κ b = linSum (fun ing => (κ ing).lower ing) b := by
  induction b with
  | nil => rfl
  | cons l ls ih => obtain ⟨ing, x⟩ := l; simp only [lowerSum, linSum]; rw [ih]

theorem dot_cons (n : Nat) (u v : Vec) :
    dot (n + 1) u v = u 0 * v 0 + dot n (fun j => u (j + 1)) (fun j => v (j + 1)) := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => rw [dot, ih]; simp only [dot]; grind

theorem linSum_blendOf (g : IngredientBox → Rat) :
    ∀ (ings : List IngredientBox) (x : Vec),
      linSum g (blendOf ings x) = dot ings.length (rowOf g ings) x
  | [], _ => rfl
  | ing :: ings, x => by
      rw [List.length_cons, dot_cons]
      simp only [blendOf, linSum, rowOf]
      rw [linSum_blendOf g ings]
      grind

theorem weightsNonneg_blendOf :
    ∀ (ings : List IngredientBox) (x : Vec),
      (∀ j < ings.length, 0 ≤ x j) → WeightsNonneg (blendOf ings x)
  | [], _, _ => by intro l hl; simp [blendOf] at hl
  | ing :: ings, x, hx => by
      intro l hl
      simp only [blendOf, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact hx 0 (by simp)
      · exact weightsNonneg_blendOf ings (fun j => x (j + 1))
          (fun j hj => hx (j + 1) (by simp; omega)) l hl

theorem nonneg_of_weightsNonneg_blendOf :
    ∀ (ings : List IngredientBox) (x : Vec),
      WeightsNonneg (blendOf ings x) → ∀ j < ings.length, 0 ≤ x j
  | [], _, _ => by intro j hj; simp at hj
  | ing :: ings, x, hw => by
      intro j hj
      cases j with
      | zero => exact hw (ing, x 0) (by simp [blendOf])
      | succ j =>
          have := nonneg_of_weightsNonneg_blendOf ings (fun j => x (j + 1))
            (fun l hl => hw l (by simp [blendOf, hl])) j (by simp at hj; omega)
          exact this

/-! ## The canonical robust rows (all of the form `rhs ≤ ∑ x · coeff`) -/

/-- Number of rows of the canonical robust LP. -/
abbrev robustM : Nat := 22

/-- Row `i` of the robust LP: (coefficient per ingredient, right-hand side). One row per
    `RobustEndpoints` inequality, both yield endpoints, equalities as two rows. -/
def robustRow (lim : FSISLimits) : Nat → (IngredientBox → Rat) × Rat
  | 0 => (fun _ => 1, 1)
  | 1 => (fun _ => -1, -1)
  | 2 => (roleInd .skeletalMeat, lim.minSkeletalMeat)
  | 3 => (fun ing => -roleInd .poultryMeat ing + -lim.maxPoultryExclWater * roleInd .waterIce ing,
          -lim.maxPoultryExclWater)
  | 4 => (roleInd .seasoning, lim.seasoningTarget)
  | 5 => (fun ing => -roleInd .seasoning ing, -lim.seasoningTarget)
  | 6 => (fun ing => -roleInd .binderSPI ing, -(0 + lim.maxFinishedSPI * lim.cookYield.lo))
  | 7 => (fun ing => -roleInd .binderSPI ing, -(0 + lim.maxFinishedSPI * lim.cookYield.hi))
  | 8 => (fun ing => -(fatK ing).upper ing, -(0 + lim.maxFat * lim.cookYield.lo))
  | 9 => (fun ing => -(fatK ing).upper ing, -(0 + lim.maxFat * lim.cookYield.hi))
  | 10 => (fun ing => -(branch1K ing).upper ing,
           -(1 + (lim.maxFatPlusAddedWater - 1) * lim.cookYield.lo))
  | 11 => (fun ing => -(branch1K ing).upper ing,
           -(1 + (lim.maxFatPlusAddedWater - 1) * lim.cookYield.hi))
  | 12 => (fun ing => -(branch2K ing).upper ing,
           -(1 + (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) * lim.cookYield.lo))
  | 13 => (fun ing => -(branch2K ing).upper ing,
           -(1 + (lim.maxFatPlusAddedWater - 1 + 4 * lim.group2Allowance) * lim.cookYield.hi))
  | 14 => (fun ing => (proteinK ing).lower ing, 0 + lim.minProtein * lim.cookYield.lo)
  | 15 => (fun ing => (proteinK ing).lower ing, 0 + lim.minProtein * lim.cookYield.hi)
  | 16 => (fun ing => (saltK ing).lower ing, 0 + lim.minSalt * lim.cookYield.lo)
  | 17 => (fun ing => (saltK ing).lower ing, 0 + lim.minSalt * lim.cookYield.hi)
  | 18 => (fun ing => -(saltK ing).upper ing, -(0 + lim.maxSalt * lim.cookYield.lo))
  | 19 => (fun ing => -(saltK ing).upper ing, -(0 + lim.maxSalt * lim.cookYield.hi))
  | 20 => (fun ing => (moistureK ing).lower ing, 1 + -1 * lim.cookYield.lo)
  | 21 => (fun ing => (moistureK ing).lower ing, 1 + -1 * lim.cookYield.hi)
  | _ => (fun _ => 0, 0)

/-- Every canonical row holds for blend `b`. -/
def RowsHold (lim : FSISLimits) (b : Blend) : Prop :=
  ∀ i < robustM, (robustRow lim i).2 ≤ linSum (robustRow lim i).1 b

theorem endpoints_of_rows {lim : FSISLimits} {b : Blend}
    (hg : 0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1)
    (hw : WeightsNonneg b) (h : RowsHold lim b) : RobustEndpoints lim b := by
  have r0 := h 0 (by decide); have r1 := h 1 (by decide); have r2 := h 2 (by decide)
  have r3 := h 3 (by decide); have r4 := h 4 (by decide); have r5 := h 5 (by decide)
  have r6 := h 6 (by decide); have r7 := h 7 (by decide); have r8 := h 8 (by decide)
  have r9 := h 9 (by decide); have r10 := h 10 (by decide); have r11 := h 11 (by decide)
  have r12 := h 12 (by decide); have r13 := h 13 (by decide); have r14 := h 14 (by decide)
  have r15 := h 15 (by decide); have r16 := h 16 (by decide); have r17 := h 17 (by decide)
  have r18 := h 18 (by decide); have r19 := h 19 (by decide); have r20 := h 20 (by decide)
  have r21 := h 21 (by decide)
  simp only [robustRow, linSum_add, linSum_neg, linSum_smul] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21
  refine
    { yieldPos := hg.1, yieldLeHi := hg.2.1, yieldHiLeOne := hg.2.2, weightsNonneg := hw,
      weightSumOne := ?_, meat := ?_, poultry := ?_, seasoning := ?_, spi := ?_, fat := ?_,
      branch1 := ?_, branch2 := ?_, protein := ?_, saltLo := ?_, saltHi := ?_, shrink := ?_ }
  all_goals
    simp only [AffineUpper, AffineLower, roleSum_eq_linSum, weightSum_eq_linSum,
      upperSum_eq_linSum, lowerSum_eq_linSum]
    grind

theorem rows_of_endpoints {lim : FSISLimits} {b : Blend} (h : RobustEndpoints lim b) :
    RowsHold lim b := by
  have e1 := h.weightSumOne; have e2 := h.meat; have e3 := h.poultry; have e4 := h.seasoning
  have e5 := h.spi; have e6 := h.fat; have e7 := h.branch1; have e8 := h.branch2
  have e9 := h.protein; have e10 := h.saltLo; have e11 := h.saltHi; have e12 := h.shrink
  simp only [AffineUpper, AffineLower, roleSum_eq_linSum, weightSum_eq_linSum,
    upperSum_eq_linSum, lowerSum_eq_linSum] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ =>
      simp only [robustRow, linSum_add, linSum_neg, linSum_smul]
      grind
  | n + 22, hn => exact absurd hn (by simp only [robustM]; omega)

/-! ## The LP data and the bridge theorems -/

/-- LP data for `min cᵀx  s.t.  A x ≥ b,  x ≥ 0`. -/
structure LPData where
  m : Nat
  n : Nat
  A : Mat
  b : Vec
  c : Vec

/-- **Canonical robust LP** built from `lim` and the ingredient list, in exact `Rat`. -/
def buildRobustLP (lim : FSISLimits) (ings : List IngredientBox) : LPData where
  m := robustM
  n := ings.length
  A := fun i j => rowOf (robustRow lim i).1 ings j
  b := fun i => (robustRow lim i).2
  c := rowOf (fun ing => ing.costPerKg) ings

/-- Point COA box at a nominal composition. -/
def nominalBox (ing : IngredientBox) (c : Comp) : IngredientBox :=
  { ing with fat := ⟨c.fat, c.fat⟩, moisture := ⟨c.moisture, c.moisture⟩,
             protein := ⟨c.protein, c.protein⟩, salt := ⟨c.salt, c.salt⟩ }

/-- Nominal LP: point COA boxes at the nominal compositions and a single yield `yNom`. -/
def nominalLimits (lim : FSISLimits) (yNom : Rat) : FSISLimits :=
  { lim with cookYield := ⟨yNom, yNom⟩ }

def nominalIngs (ings : List IngredientBox) (noms : List Comp) : List IngredientBox :=
  List.zipWith nominalBox ings noms

/-- **Nominal LP** for comparison (Price of Robustness). -/
def buildNominalLP (lim : FSISLimits) (ings : List IngredientBox) (noms : List Comp)
    (yNom : Rat) : LPData :=
  buildRobustLP (nominalLimits lim yNom) (nominalIngs ings noms)

/-- Raw cost per kg of the blend `blendOf ings x`. -/
def lpCost (ings : List IngredientBox) (x : Vec) : Rat :=
  dot ings.length (rowOf (fun ing => ing.costPerKg) ings) x

theorem mulVec_buildRobustLP (lim : FSISLimits) (ings : List IngredientBox) (x : Vec) (i : Nat) :
    mulVec (buildRobustLP lim ings).A (buildRobustLP lim ings).n x i =
      linSum (robustRow lim i).1 (blendOf ings x) := by
  rw [linSum_blendOf]; rfl

/-- **Bridge (feasible ⇒ endpoints).** Any `x ≥ 0` feasible for the canonical robust LP gives a
    blend meeting `RobustEndpoints` (given the yield guard), hence `boxRobust` compliance. -/
theorem robustLP_feasible_endpoints {lim : FSISLimits} {ings : List IngredientBox} {x : Vec}
    (hg : 0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1)
    (hx : ∀ j < (buildRobustLP lim ings).n, 0 ≤ x j)
    (hAx : ∀ i < (buildRobustLP lim ings).m,
      (buildRobustLP lim ings).b i ≤ mulVec (buildRobustLP lim ings).A (buildRobustLP lim ings).n x i) :
    RobustEndpoints lim (blendOf ings x) := by
  apply endpoints_of_rows hg (weightsNonneg_blendOf ings x hx)
  intro i hi
  have := hAx i hi
  rw [mulVec_buildRobustLP] at this
  exact this

/-- **Bridge (endpoints ⇒ feasible).** -/
theorem robustLP_of_endpoints {lim : FSISLimits} {ings : List IngredientBox} {x : Vec}
    (h : RobustEndpoints lim (blendOf ings x)) :
    (∀ j < (buildRobustLP lim ings).n, 0 ≤ x j) ∧
    ∀ i < (buildRobustLP lim ings).m,
      (buildRobustLP lim ings).b i ≤ mulVec (buildRobustLP lim ings).A (buildRobustLP lim ings).n x i := by
  refine ⟨nonneg_of_weightsNonneg_blendOf ings x h.weightsNonneg, fun i hi => ?_⟩
  rw [mulVec_buildRobustLP]
  exact rows_of_endpoints h i hi

/-- **Bridge (Farkas).** A checked inequality-form Farkas ray on the canonical robust LP proves
    that no weight vector over `ings` gives a blend meeting `RobustEndpoints lim`. -/
theorem robustLP_farkas_sound {lim : FSISLimits} {ings : List IngredientBox} {cert : FarkasCert}
    (h : checkFarkasIneq (buildRobustLP lim ings).m (buildRobustLP lim ings).n
      (buildRobustLP lim ings).A (buildRobustLP lim ings).b cert = true) :
    ∀ x : Vec, ¬ RobustEndpoints lim (blendOf ings x) := by
  intro x hE
  exact checkFarkasIneq_sound h ⟨x, robustLP_of_endpoints hE⟩

theorem checkPrimalDual_primalObj {m n : Nat} {A : Mat} {b c : Vec} {cert : PrimalDualCert}
    (h : checkPrimalDual m n A b c cert = true) :
    cert.primalObj = dot n c (Vec.ofList cert.primal) := by
  simp only [checkPrimalDual, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- Optimal-certificate check bound to the canonical robust LP (never a caller matrix). The
    certified blend must also pass full input validity (`checkValid`, P3-01). -/
def checkRobustOptimal (lim : FSISLimits) (ings : List IngredientBox) (cert : PrimalDualCert) :
    Bool :=
  let lp := buildRobustLP lim ings
  checkValid lim (blendOf ings (Vec.ofList cert.primal)) &&
    checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

/-- A checked optimal certificate gives a robust blend whose cost is within `ε` of every blend
    over `ings` that meets `RobustEndpoints lim`, and `primalObj` is its exact cost. -/
theorem checkRobustOptimal_sound {lim : FSISLimits} {ings : List IngredientBox}
    {cert : PrimalDualCert} (h : checkRobustOptimal lim ings cert = true) :
    RobustEndpoints lim (blendOf ings (Vec.ofList cert.primal)) ∧
    cert.primalObj = lpCost ings (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, RobustEndpoints lim (blendOf ings x') →
      lpCost ings (Vec.ofList cert.primal) ≤ lpCost ings x' + cert.epsilon := by
  simp only [checkRobustOptimal, Bool.and_eq_true] at h
  have hg := checkValid_yieldGuard h.1
  have hs := checkPrimalDual_sound h.2
  refine ⟨robustLP_feasible_endpoints hg hs.1 hs.2.1, checkPrimalDual_primalObj h.2, ?_⟩
  intro x' hE'
  have hf := robustLP_of_endpoints hE'
  exact hs.2.2 x' hf.1 hf.2

/-! ## Realization check (for explicit adversarial lots) -/

def checkInBox (c : Comp) (ing : IngredientBox) : Bool :=
  decide (ing.fat.lo ≤ c.fat) && decide (c.fat ≤ ing.fat.hi) &&
  decide (ing.moisture.lo ≤ c.moisture) && decide (c.moisture ≤ ing.moisture.hi) &&
  decide (ing.protein.lo ≤ c.protein) && decide (c.protein ≤ ing.protein.hi) &&
  decide (ing.salt.lo ≤ c.salt) && decide (c.salt ≤ ing.salt.hi)

def checkRealizes : Blend → List Comp → Bool
  | [], [] => true
  | l :: ls, c :: cs => checkInBox c l.1 && checkRealizes ls cs
  | _, _ => false

theorem checkRealizes_sound : ∀ (b : Blend) (r : List Comp), checkRealizes b r = true → Realizes b r
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [checkRealizes] at h
  | _ :: _, [], h => by simp [checkRealizes] at h
  | l :: ls, c :: cs, h => by
      simp only [checkRealizes, checkInBox, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨f1, f2⟩, w1⟩, w2⟩, p1⟩, p2⟩, s1⟩, s2⟩, hrest⟩ := h
      exact ⟨⟨⟨f1, f2⟩, ⟨w1, w2⟩, ⟨p1, p2⟩, ⟨s1, s2⟩⟩, checkRealizes_sound ls cs hrest⟩

/-! ## Certified Price of Robustness (P3-01) -/

/-- Every nominal composition lies in its own ingredient's COA box, one per ingredient. -/
def checkNominalInBox : List IngredientBox → List Comp → Bool
  | [], [] => true
  | ing :: ings, c :: cs => checkInBox c ing && checkNominalInBox ings cs
  | _, _ => false

theorem checkRealizes_blendOf :
    ∀ (ings : List IngredientBox) (noms : List Comp) (x : Vec),
      checkRealizes (blendOf ings x) noms = checkNominalInBox ings noms
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | ing :: ings, c :: cs, x => by
      simp only [blendOf, checkRealizes, checkNominalInBox]
      rw [checkRealizes_blendOf ings cs]

/-- Nominal compositions inside the boxes are a realization of every blend over `ings`. -/
theorem checkNominalInBox_realizes {ings : List IngredientBox} {noms : List Comp}
    (h : checkNominalInBox ings noms = true) (x : Vec) : Realizes (blendOf ings x) noms :=
  checkRealizes_sound _ _ (by rw [checkRealizes_blendOf]; exact h)

/-- Price-of-Robustness check: nominal compositions in their COA boxes, nominal yield inside
    the yield interval, both certificates `epsilon = 0`, both optimal on their canonical LPs,
    and both certified blends valid. -/
def checkPriceOfRobustness (lim : FSISLimits) (ings : List IngredientBox) (noms : List Comp)
    (yNom : Rat) (rob nom : PrimalDualCert) : Bool :=
  checkNominalInBox ings noms &&
  decide (lim.cookYield.lo ≤ yNom) && decide (yNom ≤ lim.cookYield.hi) &&
  decide (rob.epsilon = 0) && decide (nom.epsilon = 0) &&
  checkRobustOptimal lim ings rob &&
  checkRobustOptimal (nominalLimits lim yNom) (nominalIngs ings noms) nom

/-- A passing check makes `rob.primalObj - nom.primalObj` an exact Price of Robustness: the
    robust optimum over the COA box × yield interval minus the optimum at the in-box nominal
    point and in-interval nominal yield. -/
theorem checkPriceOfRobustness_sound {lim : FSISLimits} {ings : List IngredientBox}
    {noms : List Comp} {yNom : Rat} {rob nom : PrimalDualCert}
    (h : checkPriceOfRobustness lim ings noms yNom rob nom = true) :
    (∀ x : Vec, Realizes (blendOf ings x) noms) ∧ inInterval yNom lim.cookYield ∧
    rob.epsilon = 0 ∧ nom.epsilon = 0 ∧
    RobustEndpoints lim (blendOf ings (Vec.ofList rob.primal)) ∧
    rob.primalObj = lpCost ings (Vec.ofList rob.primal) ∧
    (∀ x' : Vec, RobustEndpoints lim (blendOf ings x') →
      lpCost ings (Vec.ofList rob.primal) ≤ lpCost ings x') ∧
    RobustEndpoints (nominalLimits lim yNom)
      (blendOf (nominalIngs ings noms) (Vec.ofList nom.primal)) ∧
    nom.primalObj = lpCost (nominalIngs ings noms) (Vec.ofList nom.primal) ∧
    (∀ x' : Vec, RobustEndpoints (nominalLimits lim yNom) (blendOf (nominalIngs ings noms) x') →
      lpCost (nominalIngs ings noms) (Vec.ofList nom.primal) ≤
        lpCost (nominalIngs ings noms) x') := by
  simp only [checkPriceOfRobustness, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hbox, hlo⟩, hhi⟩, her⟩, hen⟩, hr⟩, hn⟩ := h
  have sr := checkRobustOptimal_sound hr
  have sn := checkRobustOptimal_sound hn
  refine ⟨checkNominalInBox_realizes hbox, ⟨hlo, hhi⟩, her, hen, sr.1, sr.2.1, ?_, sn.1, sn.2.1, ?_⟩
  · intro x' hx'; have := sr.2.2 x' hx'; rw [her] at this; grind
  · intro x' hx'; have := sn.2.2 x' hx'; rw [hen] at this; grind

/-! ## Four-valued verdict with Farkas (`infeasible`) -/

/-- Plain `evaluate` never claims infeasibility; only a checked Farkas ray can. -/
theorem evaluate_ne_infeasible (lim : FSISLimits) (b : Blend) : evaluate lim b ≠ .infeasible := by
  unfold evaluate
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

/-- `evaluate` on `blendOf ings xs`, upgraded to `infeasible` when a Farkas ray checks against
    the canonical robust LP for `lim` and `ings`. -/
def evaluateWithFarkas (lim : FSISLimits) (ings : List IngredientBox) (xs : List Rat)
    (ray : FarkasCert) : Verdict :=
  match evaluate lim (blendOf ings (Vec.ofList xs)) with
  | .indeterminate =>
      if checkFarkasIneq (buildRobustLP lim ings).m (buildRobustLP lim ings).n
          (buildRobustLP lim ings).A (buildRobustLP lim ings).b ray then .infeasible
      else .indeterminate
  | v => v

/-- **`infeasible` soundness:** no weight vector over `ings` meets `RobustEndpoints lim`, so no
    blend of these ingredients can pass `checkRobust lim`. -/
theorem evaluate_infeasible_sound {lim : FSISLimits} {ings : List IngredientBox}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateWithFarkas lim ings xs ray = .infeasible) :
    (∀ x : Vec, ¬ RobustEndpoints lim (blendOf ings x)) ∧
    ∀ x : Vec, checkRobust lim (blendOf ings x) = false := by
  have hF : checkFarkasIneq (buildRobustLP lim ings).m (buildRobustLP lim ings).n
      (buildRobustLP lim ings).A (buildRobustLP lim ings).b ray = true := by
    unfold evaluateWithFarkas at h
    split at h
    · split at h
      · assumption
      · cases h
    · exact absurd h (evaluate_ne_infeasible lim _)
  have hno := robustLP_farkas_sound hF
  refine ⟨hno, fun x => ?_⟩
  cases hc : checkRobust lim (blendOf ings x) with
  | false => rfl
  | true => exact absurd (checkRobust_endpoints hc) (hno x)

theorem evaluateWithFarkas_verified_sound {lim : FSISLimits} {ings : List IngredientBox}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateWithFarkas lim ings xs ray = .verified) :
    ∀ (r : List Comp) (Y : Rat), Realizes (blendOf ings (Vec.ofList xs)) r →
      inInterval Y lim.cookYield → Compliant lim (blendOf ings (Vec.ofList xs)) r Y := by
  apply evaluate_verified_sound
  unfold evaluateWithFarkas at h
  split at h
  · split at h <;> cases h
  · assumption

end RobustFormulation
