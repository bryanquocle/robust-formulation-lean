import RobustFormulation

namespace RobustFormulation.WholeReview
open AllergenGraph Phase9Witnesses
set_option maxHeartbeats 16000000

-- WR-01. On A, 0 precedes 2. Rework requires 2 before 1 before 0.
def back : List ProductionRun :=
  [⟨0,"Line_A",0,sku0,[],[],.none,[1],2⟩,
   ⟨1,"Line_B",0,sku0,[],[],.none,[2],1⟩,
   ⟨2,"Line_A",1,sku0,[],[],.none,[],0⟩]
example : checkSameLineReworkCausal back = true ∧
    evaluateFrozenAllergenSchedule back = .verified := by decide +kernel
example (t : Nat → Nat) (a : t 0 < t 2) (b : t 2 < t 1) (c : t 1 < t 0) : False := by omega

-- WR-02. Feasible at x=1. The exact ray has positive transpose product.
def col : Mat := fun i _ => if i = 0 then 1 else -1
def rhs : Vec := fun i => if i = 0 then 1 else -1
def ray : FarkasCert := ⟨[1 + 1/100000000000000000000,1]⟩
example : checkPrimalDual 2 1 col rhs (fun _ => 0) ⟨[1],[0,0],0,0,0⟩ = true ∧
    checkFarkasIneq 2 1 col rhs ray = false ∧
    checkPrimalDual 1 1 (fun _ _ => 0) (fun _ => 1) (fun _ => 0)
      ⟨[0],[0],0,0,0⟩ = false := by decide +kernel

-- WR-03. The two frozen controls pass, and the all-first-bin batches fail.
open Phase6Witnesses Phase7Witnesses
example : checkFrozenDairySiloSheet siloSheet = true ∧
    checkFrozenDairySiloSheet [10000,0,0,0,0] = false ∧
    checkFrozenCpgBatchSheet cpgBatchSheet = true ∧
    checkFrozenCpgBatchSheet [500,0,0,0,0,0,0] = false := by decide +kernel

-- WR-05. The two names differ even though both are well-formed strings.
example : ("sample_@@silo_float@@" : String) ≠ "sample_0.468536" := by decide +kernel

-- WR-07. Model the generated checker after a custom rename. Compare with canonical Tier 3.
def renamed := { sku1 with name := "renamed" }
def custom : List ProductionRun := [⟨0,"Line_A",0,renamed,[.milk],[],.none,[],0⟩]
def localCatalog := [sku0,renamed,sku2,sku3,sku4,sku5,sku6]
example : (checkDesignatedPlantSchedule custom &&
    custom.all (fun r => decide (r.sku ∈ localCatalog))) = true ∧
    evaluateFrozenAllergenSchedule custom = .invalid := by decide +kernel

-- WR-08. One run, no wash, nonempty supplier advisory, no direct allergen.
def oats : AllergenSKU := ⟨"cc","oats",.declared [] [.sesame],[],[]⟩
def one : ProductionRun := ⟨0,"Line_A",0,oats,[],[],.none,[],0⟩
example : evaluateSchedule [one] = .indeterminate ∧
    evaluateDesignatedPlantSchedule [{one with palDeclared := [.sesame]}] = .verified ∧
    changeoverWashCount [{one with palDeclared := [.sesame]}] = 0 := by decide +kernel

-- WR-09. SKU0 makes no milk-free claim. Both statements name milk.
def extra : ProductionRun := ⟨0,"Line_B",0,sku0,[.milk],[.milk],.dedicatedLine,[],0⟩
example : checkLabelConsistent [extra] extra = true ∧
    evaluateFrozenAllergenSchedule [extra] = .verified ∧
    checkDisjoint extra.declaredLabel extra.palDeclared = false := by decide +kernel

-- WR-12. Model scope only. Passing the milk control leaves prior history.
example : checkScheduleSafe b7Milk = true ∧
    checkStrictDedicatedFree b7Milk (b7Milk[1]'(by decide)) = false := by decide +kernel

-- WR-13. Moving 100 g from beef to water only passes under the changed scale.
def shifted : List Rat := [204/5,163/5,109/5,17/10,8/5,3/2]
example : checkPlantBatch defaultFSISLimits Phase5Witnesses.ings5 defaultScale shifted = false ∧
    checkPlantBatch defaultFSISLimits Phase5Witnesses.ings5
      {defaultScale with taus := [0,0,0,0,0,0]} shifted = true := by decide +kernel

-- Core controls. Empty valid slab, impossible sum, degenerate signed functional, zero LP.
def singleton : SlabBox 1 := ⟨fun _ => 1/2, fun _ => 1/2, 1/2, 1/2⟩
example : checkSlabBoxValid (n := 0) ⟨fun _ => 0,fun _ => 0,0,0⟩ = true ∧
    checkSlabBoxValid (n := 0) ⟨fun _ => 0,fun _ => 0,1,1⟩ = false ∧
    slabUpper 1 (fun _ => -3) singleton = -3/2 ∧
    slabLower 1 (fun _ => -3) singleton = -3/2 ∧
    checkFarkasIneq 0 0 col rhs ⟨[]⟩ = false ∧
    checkPrimalDual 0 0 col rhs rhs ⟨[],[],0,0,0⟩ = true ∧
    checkPrimalDual 0 0 col rhs rhs ⟨[],[],0,0,-1⟩ = false := by decide +kernel

end RobustFormulation.WholeReview
