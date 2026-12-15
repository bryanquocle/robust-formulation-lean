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
