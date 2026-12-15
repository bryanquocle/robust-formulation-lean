import RobustFormulation.Witnesses

/-!
# Phase 3 remediation regressions

Mutation and control tests for `audits/phase-3/Gemini-Dispositions-and-Remediation-Handoff.md`
(P3-01, P3-02, P3-04, P3-06, P3-08 Lean side). `audits/phase-3/Phase3-Handoff.md` and
`audits/phase-3/replay.py` are left unchanged as baseline evidence against `aa20710`.
Every check is kernel-checked (`decide +kernel`), so a regression breaks `lake build`.
-/

namespace RobustFormulation.Phase3Regressions
open RobustFormulation RobustFormulation.Witnesses

set_option maxHeartbeats 16000000

/-! ## P3-01: certified Price of Robustness -/

-- control: the shipped Case A premium is certified
example : checkPriceOfRobustness L ings noms yNom robustCert nominalCert = true := by decide +kernel

/-- Beef nominal fat 0.17, below its COA minimum 0.18. -/
def nomsOutside : List Comp := ⟨17/100, 31/50, 17/100, 0⟩ :: noms.tail

example : checkNominalInBox ings nomsOutside = false := by decide +kernel
example : checkPriceOfRobustness L ings nomsOutside yNom robustCert nominalCert = false := by
  decide +kernel
-- nominal yield outside [0.88, 0.92]
example : checkPriceOfRobustness L ings noms (87/100) robustCert nominalCert = false := by
  decide +kernel
example : checkPriceOfRobustness L ings noms (93/100) robustCert nominalCert = false := by
  decide +kernel
-- one nominal composition missing (length mismatch)
example : checkNominalInBox ings noms.dropLast = false := by decide +kernel
-- nonzero epsilon is rejected even when the certificate is otherwise optimal
example : checkPriceOfRobustness L ings noms yNom { robustCert with epsilon := 1 } nominalCert = false := by
  decide +kernel
-- checkRobustOptimal now requires checkValid (out-of-domain limit -> rejected)
example : checkRobustOptimal { L with minProtein := -1 } ings robustCert = false := by decide +kernel

/-! ## P3-02: conditional feasible control for the Case C box -/

/-- Case C box with a conditional beef protein floor of 0.12 (1 - 0.22 fat - 0.64 water - 0.02). -/
def wideConditional : List IngredientBox :=
  widened.map fun i => if i.name = "beef_80_20" then { i with protein := ⟨12/100, i.protein.hi⟩ } else i

def condWeights : List Rat := [968/1000, 0, 0, 0, 17/1000, 15/1000]

example : evaluate L (blendOf wideConditional (Vec.ofList condWeights)) = .verified := by decide +kernel
example : allBelow robustM (fun i => decide ((buildRobustLP L wideConditional).b i ≤
    mulVec (buildRobustLP L wideConditional).A 6 (Vec.ofList condWeights) i)) = true := by
  decide +kernel
-- Case C itself stays infeasible
example : evaluateWithFarkas L widened robustCert.primal caseCRay = .infeasible := by decide +kernel

/-! ## P3-04: Case C and Case D identity bindings break under mutation -/

example : decide (caseDWeights = [1/5, 0, 71/125, 1/5, 17/1000, 3/200]) = false := by decide +kernel
example : roleSum .skeletalMeat (blendOf ings (Vec.ofList [1/5, 0, 71/125, 1/5, 17/1000, 3/200])) ≠ 0 := by
  decide +kernel
/-- Case C with beef protein minimum 0.07 instead of the declared 0.08. -/
def widenedMutated : List IngredientBox :=
  ings.map fun i =>
    if i.name = "beef_80_20" then { i with protein := ⟨7/100, i.protein.hi⟩ }
    else if i.name = "pork_50_50" then { i with protein := ⟨caseCPorkProteinMin, i.protein.hi⟩ }
    else i
example : decide (widenedMutated = widened) = false := by decide +kernel
example : decide (widenedMutated = widenProteinMin ings) = false := by decide +kernel

/-! ## P3-06: mass closure -/

/-- The pre-remediation Case B lot (beef moisture 0.64, pork 0.42), not mass-closed. -/
def oldLot : List Comp := ⟨11/50, 16/25, 4/25, 0⟩ :: ⟨53/100, 21/50, 9/100, 0⟩ :: advLot.drop 2

example : oldLot.all (fun c => decide (c.fat + c.moisture + c.protein + c.salt ≤ 1)) = false := by
  decide +kernel
example : advLot.all (fun c => decide (c.fat + c.moisture + c.protein + c.salt ≤ 1)) = true := by
  decide +kernel
example : checkRealizes nominalBlend advLot = true := by decide +kernel

/-! ## P3-08 (Lean side): tight contradictions certify exactly -/

def tinyA : Mat := Mat.ofLists [[1], [-1]]
def tinyB : Vec := Vec.ofList [1, -9999999999/10000000000]
def nearB : Vec := Vec.ofList [1, -10000000001/10000000000]

example : checkFarkasIneq 2 1 tinyA tinyB ⟨[1, 1]⟩ = true := by decide +kernel
example : checkFarkasIneq 2 1 tinyA tinyB ⟨[1/2, 1/2]⟩ = true := by decide +kernel
example : ¬ ∃ x : Vec, (∀ j < 1, 0 ≤ x j) ∧ (∀ i < 2, tinyB i ≤ mulVec tinyA 1 x i) :=
  checkFarkasIneq_sound (cert := ⟨[1, 1]⟩) (by decide +kernel)
-- near-boundary feasible control: the same ray does not check
example : checkFarkasIneq 2 1 tinyA nearB ⟨[1, 1]⟩ = false := by decide +kernel

end RobustFormulation.Phase3Regressions
