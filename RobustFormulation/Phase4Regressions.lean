import RobustFormulation.Phase4Witnesses

/-!
# Phase 4 regressions (coupled mass-closure simplex)

Mutation and control tests for `audits/phase-4/Phase4-Spec-and-Handoff.md` §1.C. Every check is
kernel-checked (`decide +kernel`), so a regression breaks `lake build`.
-/

namespace RobustFormulation.Phase4Regressions
open RobustFormulation RobustFormulation.Witnesses RobustFormulation.Phase4Witnesses

set_option maxHeartbeats 16000000

/-! ## 1. Non-emptiness guard: lower corner above 100% ⇒ `.invalid` -/

/-- Beef with fat 0.18 + moisture 0.66 + protein 0.17 = 1.01 at its lower corner. Every interval
    is still inside `[0, 1]` with `lo ≤ hi`, so only the coupled guard can catch it. -/
def beefOverfull : IngredientBox :=
  ⟨"beef_80_20", .skeletalMeat, .group1, ⟨18/100, 22/100⟩, ⟨66/100, 70/100⟩, ⟨17/100, 18/100⟩,
    ⟨0, 0⟩, 31/5⟩

def ingsOverfull : List IngredientBox := beefOverfull :: ings.tail
def overfullBlend : Blend := blendOf ingsOverfull (Vec.ofList coupledRobustCert.primal)

example : checkCoupledLineValid (beefOverfull, 0) = false := by decide +kernel
example : checkLineValid (beefOverfull, 0) = true := by decide +kernel
example : evaluateCoupled L overfullBlend = .invalid := by decide +kernel
-- the v1 checker has no such guard
example : evaluate L overfullBlend ≠ .invalid := by decide +kernel
-- control: the shipped ingredients pass the guard
example : ings.all (fun i => checkCoupledLineValid (i, 0)) = true := by decide +kernel
-- boundary: lower corner exactly 1 passes
example : checkCoupledLineValid
    ({ beefOverfull with moisture := ⟨65/100, 70/100⟩ }, 0) = true := by decide +kernel

/-! ## 2. Nominal mass closure in `checkCoupledPriceOfRobustness` -/

/-- Beef nominal 0.22 fat + 0.64 moisture + 0.17 protein = 1.03: inside the COA box, not closed. -/
def nomsHeavy : List Comp := ⟨22/100, 64/100, 17/100, 0⟩ :: noms.tail

example : checkNominalInBox ings nomsHeavy = true := by decide +kernel
example : checkNominalCoupledInBox ings nomsHeavy = false := by decide +kernel
example : checkCoupledPriceOfRobustness L ings nomsHeavy yNom coupledRobustCert nominalCert = false := by
  decide +kernel
-- positive control: the shipped nominal compositions pass
example : checkNominalCoupledInBox ings noms = true := by decide +kernel
example : checkCoupledPriceOfRobustness L ings noms yNom coupledRobustCert nominalCert = true := by
  decide +kernel
-- length mismatch
example : checkNominalCoupledInBox ings noms.dropLast = false := by decide +kernel
-- nominal yield outside [0.88, 0.92]
example : checkCoupledPriceOfRobustness L ings noms (87/100) coupledRobustCert nominalCert = false := by
  decide +kernel

/-! ## 3. Strict separation and the unphysical corner -/

example : evaluateCoupled L coupledBlend = .verified := by decide +kernel
example : evaluate L coupledBlend = .indeterminate := by decide +kernel
example : ¬ Compliant L coupledBlend unphysicalCornerLot (23/25) := corner_not_compliant
example : ¬ RealizesCoupled coupledBlend unphysicalCornerLot := corner_not_coupled
-- the v1 robust optimum is also coupled-verified (the coupled model is a relaxation)
example : checkCoupledRobust L (blendOf ings (Vec.ofList robustCert.primal)) = true := by
  decide +kernel
-- the v1 certificate is not optimal on the coupled LP (it costs more)
example : checkCoupledRobustOptimal L ings robustCert = false := by decide +kernel

/-! ## 4. Epsilon and limit-domain guards -/

-- negative epsilon rejected by the optimality check itself (RT-06)
example : checkCoupledRobustOptimal L ings { coupledRobustCert with epsilon := -1 } = false := by
  decide +kernel
-- epsilon = 1 still passes optimality (ε ≥ 0 is general) but the Price of Robustness needs 0
example : checkCoupledRobustOptimal L ings { coupledRobustCert with epsilon := 1 } = true := by
  decide +kernel
example : checkCoupledPriceOfRobustness L ings noms yNom
    { coupledRobustCert with epsilon := 1 } nominalCert = false := by decide +kernel
example : checkCoupledPriceOfRobustness L ings noms yNom
    coupledRobustCert { nominalCert with epsilon := 1 } = false := by decide +kernel
-- out-of-domain limits
example : checkCoupledRobustOptimal { L with minProtein := -1 } ings coupledRobustCert = false := by
  decide +kernel
example : checkCoupledRobustOptimal { L with cookYield := ⟨0, 23/25⟩ } ings coupledRobustCert = false := by
  decide +kernel
example : checkCoupledRobustOptimal { L with cookYield := ⟨22/25, 101/100⟩ } ings coupledRobustCert = false := by
  decide +kernel

end RobustFormulation.Phase4Regressions

/-! # Gate 3 remediation regressions (`audits/phase-4/Phase4-Remediation-Handoff.md`)

`audits/phase-4/Phase4Attack.lean` is kept unchanged as baseline evidence against `01a5ee8`. -/

namespace RobustFormulation.Phase4Gate3
open RobustFormulation RobustFormulation.Witnesses RobustFormulation.Phase4Witnesses

set_option maxHeartbeats 16000000

/-! ## P4-01: weight-list length must match the ingredient list -/

/-- Seven weights for six ingredients (the attack's `extra`). -/
def extraWeights : List Rat := coupledRobustCert.primal ++ [-1]
/-- Five weights for six ingredients. -/
def shortWeights : List Rat := coupledRobustCert.primal.dropLast

theorem p401_extra_invalid :
    evaluateCoupledWithFarkas L ings extraWeights coupledCaseCRay = .invalid := by decide +kernel
theorem p401_extra_with_valid_ray_invalid :
    evaluateCoupledWithFarkas L widened extraWeights coupledCaseCRay = .invalid := by decide +kernel
theorem p401_short_with_valid_ray_invalid :
    evaluateCoupledWithFarkas L widened shortWeights coupledCaseCRay = .invalid := by decide +kernel
theorem p401_short_invalid :
    evaluateCoupledWithFarkas L ings shortWeights coupledCaseCRay = .invalid := by decide +kernel
/-- The attack's reordered list (pork moved to the end, its zero weight omitted). -/
theorem p401_reordered_invalid :
    evaluateCoupledWithFarkas L (ings.take 1 ++ ings.drop 2 ++ (ings.drop 1).take 1)
      [968/1000, 0, 0, 17/1000, 15/1000] coupledCaseCRay = .invalid := by decide +kernel
-- the theorem form covers every list and ray
example : evaluateCoupledWithFarkas L widened extraWeights coupledCaseCRay = .invalid :=
  evaluateCoupledWithFarkas_length_mismatch _ _ _ _ (by decide)
-- controls: full-length lists still reach the verified and infeasible verdicts
example : evaluateCoupledWithFarkas L ings coupledRobustCert.primal coupledCaseCRay = .verified := by
  decide +kernel
example : evaluateCoupledWithFarkas L widened coupledRobustCert.primal coupledCaseCRay = .infeasible := by
  decide +kernel

/-! ## P4-02: rounded display values are not certified -/

/-- Display rounding with the 0.01% excess taken off water (beef 40.2%, pork 33.0%,
    water 21.99%, SPI 1.76%, salt 1.55%, seasoning 1.5%). Sums to exactly 1. -/
def roundedWeights : List Rat := [402/1000, 33/100, 2199/10000, 176/10000, 155/10000, 15/1000]
def roundedBlend : Blend := blendOf ings (Vec.ofList roundedWeights)

theorem p402_rounded_sums_to_one : weightSum roundedBlend = 1 := by decide +kernel
theorem p402_rounded_rejected : evaluateFrozenCoupledBenchmark roundedBlend = .indeterminate := by
  decide +kernel
/-- Its worst-case raw fat 0.264054 exceeds the 30% x 0.88 = 0.264 row. -/
theorem p402_rounded_fat : coupledUpperSum fatK roundedBlend = 264054/1000000 := by decide +kernel
/-- The plain 3-decimal display (water 22.0%) sums to 100.01%: `.invalid`. -/
theorem p402_display_sum_invalid :
    evaluateFrozenCoupledBenchmark
      (blendOf ings (Vec.ofList [402/1000, 33/100, 22/100, 176/10000, 155/10000, 15/1000])) =
      .invalid := by decide +kernel
-- control: the exact optimum passes
example : evaluateFrozenCoupledBenchmark coupledBlend = .verified := by decide +kernel

/-! ## P4-03: frozen coupled benchmark and designated Price of Robustness -/

theorem p403_frozen_verified : evaluateFrozenCoupledBenchmark coupledBlend = .verified := by
  decide +kernel
theorem p403_frozen_check : checkFrozenCoupledBenchmark coupledBlend = true := by decide +kernel
/-- The unphysical corner lot is why the v1 frozen benchmark rejects the same blend. -/
theorem p403_v1_frozen_rejects : evaluateFrozenFSISBenchmark coupledBlend = .indeterminate := by
  decide +kernel
theorem p403_corner_excluded : ¬ RealizesCoupled coupledBlend unphysicalCornerLot :=
  corner_not_coupled

/-- Nominal optimum at Y = 0.88, same limits, prices and COA boxes (attack `lowCert`). -/
def lowCert : PrimalDualCert := ⟨[(44819/162500), (677177/1625000), (847283/3250000), (11/625), (3541/250000), (3/200)], [(1/100), (0), (0), (0), (347379/65000), (0), (4012703/130000), (0), (1787/650), (0), (0), (0), (0), (0), (2577/65), (0), (29/100), (0), (0), (0), (0), (0)], (979009413/325000000), (979009413/325000000), 0⟩
/-- Nominal optimum at Y = 0.92 (attack `highCert`). -/
def highCert : PrimalDualCert := ⟨[(46921/162500), (707743/1625000), (739197/3250000), (23/1250), (3719/250000), (3/200)], [(1/100), (0), (0), (0), (347379/65000), (0), (4012703/130000), (0), (1787/650), (0), (0), (0), (0), (0), (2577/65), (0), (29/100), (0), (0), (0), (0), (0)], (1022177867/325000000), (1022177867/325000000), 0⟩

-- the generic check still accepts other in-range baselines (scenario exploration)
example : checkCoupledPriceOfRobustness L ings noms (22/25) coupledRobustCert lowCert = true := by
  decide +kernel
example : checkCoupledPriceOfRobustness L ings noms (23/25) coupledRobustCert highCert = true := by
  decide +kernel
-- the designated predicate does not
theorem p403_designated_rejects_low : checkDesignatedCoupledPoR coupledRobustCert lowCert = false := by
  decide +kernel
theorem p403_designated_rejects_high :
    checkDesignatedCoupledPoR coupledRobustCert highCert = false := by decide +kernel
theorem p403_designated_rejects_eps_rob :
    checkDesignatedCoupledPoR { coupledRobustCert with epsilon := 1 } nominalCert = false := by
  decide +kernel
theorem p403_designated_rejects_eps_nom :
    checkDesignatedCoupledPoR coupledRobustCert { nominalCert with epsilon := 1 } = false := by
  decide +kernel
-- the exact designated pair passes
example : checkDesignatedCoupledPoR coupledRobustCert nominalCert = true := by decide +kernel

/-! ## P4-06: coupledUpper is sound everywhere, exact only on coefficients in {-4, 0, 1} -/

def salty : IngredientBox := ⟨"salt", .salt, .none, ⟨0, 0⟩, ⟨1/10, 1/10⟩, ⟨0, 0⟩, ⟨0, 1⟩, 1⟩
def saltyCorner : Comp := ⟨0, 1/10, 0, 9/10⟩

theorem p406_salty_valid : checkCoupledLineValid (salty, 1) = true := by decide +kernel
theorem p406_salty_bound : LinCoeff.coupledUpper ⟨0, 0, 0, 2⟩ salty = 19/10 := by decide +kernel
theorem p406_corner_in_box : saltyCorner.InCoupledBox salty := by
  unfold Comp.InCoupledBox Comp.InBox Comp.MassClosed inInterval saltyCorner salty
  decide +kernel
theorem p406_corner_value : LinCoeff.eval ⟨0, 0, 0, 2⟩ saltyCorner = 9/5 := by decide +kernel
/-- The supremum is 9/5 (salt ≤ 1 - 1/10); the bound 19/10 is sound but not tight here. -/
theorem p406_sup_le_nine_fifths {c : Comp} (h : c.InCoupledBox salty) :
    LinCoeff.eval ⟨0, 0, 0, 2⟩ c ≤ 9/5 := by
  have hf := h.1.1.1; have hw := h.1.2.1.1; have hp := h.1.2.2.1.1; have hm := h.2
  simp only [salty] at hf hw hp
  unfold Comp.MassClosed at hm
  unfold LinCoeff.eval
  grind
example {c : Comp} (h : c.InCoupledBox salty) : LinCoeff.eval ⟨0, 0, 0, 2⟩ c ≤ 19/10 :=
  p406_salty_bound ▸ LinCoeff.eval_le_coupledUpper _ h

/-! ## P4-07: minimal 3-row Case C certificate (rows 1, 6, 15) -/

def proteinRay : FarkasCert :=
  ⟨[0, 2/25, 0, 0, 0, 0, 4/5, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]⟩

theorem p407_ray_checks :
    checkFarkasIneq (buildCoupledRobustLP L widened).m (buildCoupledRobustLP L widened).n
      (buildCoupledRobustLP L widened).A (buildCoupledRobustLP L widened).b proteinRay = true := by
  decide +kernel
theorem p407_margin :
    dot 22 (Vec.ofList proteinRay.ray) (buildCoupledRobustLP L widened).b = 51/3125 := by
  decide +kernel
theorem p407_no_coupled_blend : ∀ x : Vec, ¬ CoupledEndpoints L (blendOf widened x) :=
  coupledRobustLP_farkas_sound p407_ray_checks
theorem p407_verdict :
    evaluateCoupledWithFarkas L widened coupledRobustCert.primal proteinRay = .infeasible := by
  decide +kernel

end RobustFormulation.Phase4Gate3
