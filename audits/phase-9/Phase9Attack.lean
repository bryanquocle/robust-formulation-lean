import RobustFormulation.Phase9Witnesses

namespace RobustFormulation.Gate9
open AllergenGraph Phase9Witnesses
set_option maxHeartbeats 16000000

def mk (i : Nat) (s : AllergenSKU) (line := "Line_A") : ProductionRun :=
  ⟨i,line,i,s,skuDirect s,[],.none,[],0⟩
def dep (r : ProductionRun) (id : Nat) (rank := 1) : ProductionRun :=
  {r with reworkParents := [id], topoRank := rank}

-- P9-01. The union of the two precedence relations is cyclic.
def future := [dep (mk 0 sku1) 1, mk 1 sku1]
def loopAB := [dep (mk 0 sku1) 3, mk 1 sku1,
  dep (mk 2 sku1 "Line_B") 1, mk 3 sku1 "Line_B"]
example : checkReworkGraphValid future = true ∧
    evaluateFrozenAllergenSchedule future = .verified ∧
    evaluateFrozenAllergenSchedule loopAB = .verified := by decide +kernel

-- P9-02. Typed parent edge must survive ingestion.
def src := mk 0 sku5
def dst := dep (mk 1 sku2 "Line_B") 0
example : evaluateFrozenAllergenSchedule [src,dst] = .indeterminate ∧
    evaluateFrozenAllergenSchedule [src,mk 1 sku2 "Line_B"] = .verified ∧
    evaluateFrozenAllergenSchedule [src,dep dst 9] = .invalid ∧
    evaluateFrozenAllergenSchedule [src,src] = .invalid := by decide +kernel

-- P9-03. Identical input and budget, different verdicts as K varies.
def splitAB := [mk 0 sku2,mk 1 sku3 "Line_B"]
example : evaluateFrozenAllergenSchedule splitAB = .verified ∧
    changeoverWashCount splitAB = 0 ∧
    evaluateScheduleWithAntichain 0 splitAB K2 = .infeasible ∧
    evaluateScheduleWithAntichain 0 splitAB [] = .verified := by decide +kernel
def merged := { dep (mk 1 sku3) 0 with declaredLabel := skuDirect sku3 ++ skuDirect sku2 }
example : evaluateScheduleWithAntichain 0 [mk 0 sku2,merged] K2 = .verified ∧
    checkAntichainCovered [mk 0 sku2,merged] K2 = false ∧
    checkSubSet (skuDirect sku2) (skuDirect sku3) = false := by decide +kernel

-- P9-04. Contradictory label statements survive frozen membership.
example : evaluateFrozenAllergenSchedule [{mk 0 sku0 with palDeclared := [.peanut]}] = .verified ∧
    evaluateFrozenAllergenSchedule [{mk 0 sku0 with declaredLabel := [.peanut]}] = .verified ∧
    evaluateFrozenAllergenSchedule [{mk 0 sku1 with palDeclared := [.milk]}] = .verified := by
  decide +kernel

-- P9-05. A fresh call forgets prior production. Strict policy only applies to marked runs.
def milkB := mk 0 sku1 "Line_B"
def nextB := mk 1 sku1 "Line_B"
def nutState : LineState := ⟨[.treeNut .walnut],[],false⟩
example : evaluateFrozenAllergenSchedule [mk 0 sku3] = .verified ∧
    evaluateFrozenAllergenSchedule [mk 1 sku2] = .verified ∧
    evaluateFrozenAllergenSchedule [mk 0 sku3,mk 1 sku2] = .indeterminate ∧
    checkLineFrom [mk 1 sku2] nutState [mk 1 sku2] = false ∧
    checkLineFrom [milkB] ⟨[],[],true⟩ [milkB] = false := by decide +kernel
example : checkStrictDedicatedSafe [milkB,nextB] = true ∧
    checkStrictDedicatedFree [milkB,nextB] nextB = false ∧
    checkStrictDedicatedSafe [milkB,{nextB with cleaningBefore := .dedicatedLine}] = false ∧
    evaluateFrozenAllergenSchedule [milkB,{nextB with cleaningBefore := .dedicatedLine}] =
      .verified := by decide +kernel

-- P9-06. Possible supplier exposure and equipment history take different paths.
def possible := mk 0 {sku1 with id := "CC", name := "possible", profile := .declared [.milk] [.sesame], freeFromClaims := []}
def washed := {mk 1 {sku1 with id := "R", name := "plain", freeFromClaims := []} with cleaningBefore := .validatedWetWash [.milk,.treeNut .walnut] true}
def child := dep (mk 2 sku1 "Line_B") 1
def history := [mk 0 sku3,washed,child]
example : evaluateDesignatedPlantSchedule [possible,mk 1 sku1] = .verified ∧
    evaluateDesignatedPlantSchedule [possible,dep (mk 1 sku1 "Line_B") 0] = .indeterminate ∧
    evaluateDesignatedPlantSchedule history = .verified ∧
    checkStrictDedicatedFree history child = true ∧
    decide (Allergen.treeNut .walnut ∈ effectiveSupplierCC history child) = false ∧
    decide (Allergen.treeNut .walnut ∈ effectiveDirect history child) = false := by decide +kernel

-- P9-07. Paired control of the category-collapse demonstration.
example : checkNineBitLineFrom [] b2NineBit = true ∧
    evaluateSchedule b2NineBit = .indeterminate ∧
    (b2NineBit.all (fun r => checkSubSet (effectiveDirect b2NineBit r) r.declaredLabel)) = true ∧
    (runStateBefore b2NineBit (b2NineBit[3]'(by decide))).any (fun st =>
      decide (Allergen.treeNut .walnut ∈ st.unmitigatedResidue)) = true ∧
    evaluateSchedule b7Milk = .verified ∧ evaluateSchedule b7Walnut = .indeterminate := by
  decide +kernel

-- P9-08. Typed, passing and failed swabs differ.
example : evaluateFrozenAllergenSchedule b5Passed = .verified ∧
    evaluateFrozenAllergenSchedule b5Failed = .indeterminate ∧
    evaluateDesignatedPlantSchedule [mk 0 {sku1 with name := "\u00a0"}] = .verified := by
  decide +kernel

-- P9-09. Isolate the sesame label omission with two claim-free recipients.
def recipient := {sku2 with freeFromClaims := []}
def mid := {dep (mk 1 recipient) 0 with declaredLabel := skuDirect sku5}
def last := {dep (mk 2 recipient) 1 2 with declaredLabel := [.milk,.treeNut .almond,.peanut,.soybean]}
example : evaluateSchedule [src,mid,last] = .indeterminate ∧
    evaluateSchedule [src,mid,{last with declaredLabel := skuDirect sku5}] = .verified ∧
    evaluateSchedule [src,{mk 1 sku4 with declaredLabel := skuDirect sku5, reworkParents := [0], topoRank := 1}] = .indeterminate := by decide +kernel

-- P9-10. Input classification is trusted even for a recognized source string.
def wrong := {sku0 with nonMajorIngredients := ["peanut"]}
example : evaluateDesignatedPlantSchedule [mk 0 wrong] = .verified ∧
    evaluateFrozenAllergenSchedule [mk 0 wrong] = .invalid ∧
    (categoryMembers .fish).length = 5 ∧ (categoryMembers .crustaceanShellfish).length = 4 := by
  decide +kernel

-- P9-11. Empty plan, repeated product and ineffective work at slot zero.
def noopWash := {mk 0 sku0 with cleaningBefore := .validatedWetWash [] true}
example : evaluateFrozenAllergenSchedule [] = .verified ∧
    evaluateFrozenAllergenSchedule [milkB,nextB] = .verified ∧
    changeoverWashCount [noopWash] = 1 ∧
    evaluateScheduleWithAntichain 0 [noopWash] [] = .indeterminate := by decide +kernel

-- P9-06 controls. Failed parent residue is not promoted into intentional ingredients.
def badHistory := [mk 0 sku3, {washed with cleaningBefore := .none},child]
example : evaluateDesignatedPlantSchedule badHistory = .indeterminate ∧
    decide (Allergen.treeNut .walnut ∈ effectiveDirect badHistory child) = false ∧
    checkRunCompliant badHistory emptyLineState child = true := by decide +kernel

-- P9-12. The benchmark preflight references every canonical SKU.
example : skus7.all (fun s => (b1Runs ++ b2Opt ++ b3Opt ++ b6Runs ++ b7Dedicated ++ b7Milk).any
    (fun r => decide (r.sku = s))) = true := by decide +kernel

end RobustFormulation.Gate9
