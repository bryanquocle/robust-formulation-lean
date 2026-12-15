import RobustFormulation.Phase8_1Witnesses

namespace RobustFormulation.Gate81
open Phase8_1Witnesses
set_option maxHeartbeats 16000000

-- P81-01. A donated reserve changes the optimum, not the scale tolerances.
def donated := stocks7.map fun s =>
  if s.name = "microbial_protein" then { s with costPerKg := 0 } else s
def donationCert : PrimalDualCert :=
  ⟨[44285107/752400000,349/1000,0,399/5000,0,4847/4750000,299/5000],
   [0,0,1/5760,0,0,0,17/153600,0,0,0,0,0,16741/115200,0,1729/3840,0,0,223/384],
   90011591/273600000,90011591/273600000,0⟩
example : checkBioOpScaleOptimal Lsphere resilientCaps op5 donated resilientDepot donationCert = true ∧
    checkBioOpScaleDeployable Lsphere resilientCaps op5 donated resilientDepot donationCert = false ∧
    evaluateBioOpDepotBatch Lsphere resilientCaps op5 donated resilientDepot
      (bioScaleSheet resilientDepot 7 donationCert) = .invalid := by decide +kernel

-- P81-02. Exact generic limit at a rounding boundary.
def slack (o : BioOpSpec) (i : Nat) :=
  bioOpDepotSlack Lsphere resilientCaps o stocks7 resilientDepot opGuardDepotSheet i
def edge : BioOpSpec := { defaultBioOpSpec with margins :=
  { defaultBioMargins with marginKcal := 25247755/1000000 + 1/10000000000000000 } }
example : slack edge 2 = -1/9500000000000000 ∧
    evaluateBioOpDepotBatch Lsphere resilientCaps edge stocks7 resilientDepot
      opGuardDepotSheet = .indeterminate := by decide +kernel

-- P81-03. Shape and stock validation precede scale certification.
example : checkBioOpScaleDeployable Lsphere [] defaultBioOpSpec stocks7 resilientDepot
    opScaleCert = false := by decide +kernel
def negativeSugar : List Rat := [315/10000,3439/10000,1439/10000,636/10000,-1/1000000,
  17/10000,161/10000]
example : evaluateBioOp Lsphere resilientCaps defaultBioOpSpec
    (bioRationOf stocks7 (Vec.ofList negativeSugar)) = .invalid := by decide +kernel

-- P81-04. Tier 2 trims ASCII only and accepts a visually blank NBSP name.
def blank := stocks7.map fun s =>
  if s.name = "wheat_flour" then { s with name := "\u00a0" } else s
example : evaluateDesignatedOpDepotBatch Lsphere resilientCaps defaultBioOpSpec blank
    resilientDepot opGuardDepotSheet = .verified := by decide +kernel

-- P81-05. Guarded vs unbuffered survival, changing one uncertainty axis at a time.
def passes (o : BioOpSpec) (d : BioDepotSpec := resilientDepot) :=
  checkBioOpDepotBatch Lsphere resilientCaps o stocks7 d opGuardDepotSheet
def wider (q : Rat) : BioDepotSpec :=
  { resilientDepot with taus := resilientDepot.taus.map (· * q) }
example : slack defaultBioOpSpec 3 = 2281/500000 ∧ slack defaultBioOpSpec 8 = 3/1750 ∧
    passes { defaultBioOpSpec with deltaP := 679/13571 } = true ∧
    passes { defaultBioOpSpec with deltaP := 679/13571 + 1/10000000 } = false ∧
    passes (unbufferedOpSpec 2000 (1371029/22371029)) = true ∧
    passes (unbufferedOpSpec 2000 (1371029/22371029 + 1/10000000)) = false := by decide +kernel
example : passes defaultBioOpSpec (wider (609883/607602)) = true ∧
    passes defaultBioOpSpec (wider (609883/607602 + 1/10000000)) = false ∧
    passes op5 (wider (7288245/2238694)) = true ∧
    passes op5 (wider (7288245/2238694 + 1/10000000)) = false := by decide +kernel

-- Equal mass segregation outside homogeneity. Low Vitamin A at lower bin endpoints.
def portionA := (19/20 : Rat) * ((3429/10000)*60 + (634/10000)*5000 + (168/100000)*160000)
example : 570 ≤ portionA ∧ portionA - (2/10000)*160000 < 550 := by decide +kernel

-- P81-06. A sensitivity test outside the declared fiber band.
example : passes { defaultBioOpSpec with fibMax := 2001 } = true ∧
    slack { defaultBioOpSpec with fibMax := 2002 } 3 = -2604187/1000000000 ∧
    passes { defaultBioOpSpec with fibMax := 2002 } = false := by decide +kernel

-- P81-07. A portion proposition alone does not constrain the proximate realization.
example : BioOpSlabCompliant Lsphere [] (unbufferedOpSpec (-1) 0) [] := by
  intro r lys vit afl don e a _ _ _ _ _ h0 h1
  exact absurd (Rat.le_trans h0 h1 : (0 : Rat) ≤ -1) (by decide)
example : checkBioOpValid Lsphere [] (unbufferedOpSpec (-1) 0) = false := by decide +kernel

def wheat : BioCommodity := stocks7[0]'(by decide)
def wheatOnly : BioRation := [(wheat, 1/2)]
def loose : BioLimits := { Lsphere with minVitAUg := 0, minLysineG := 1 }
def fake : List BioComp := [⟨1,1,0,0,0⟩]
example : BioPortionCompliant loose [1] zeroOp wheatOnly fake [3] [0] [0] [100] 0 1 := by
  refine ⟨?_, ?_, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    simp [wheatOnly] at hl
    subst l
    decide +kernel
  · intro l hl
    simp [wheatOnly] at hl
    subst l
    decide +kernel
  · intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    decide +kernel
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, trivial⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, trivial⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, trivial⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩, trivial⟩
  · decide +kernel
example : ¬ RealizesBio wheatOnly fake := by
  intro h
  have bad : (1 : Rat) ≤ 1/40 := h.1.1.1.2
  exact absurd bad (by decide +kernel)

-- P81-08. Same six positive multipliers suffice for both scenarios.
def shortRay : FarkasCert :=
  ⟨[0,0,17465,173600,0,0,0,0,221474,0,0,0,14098310,129153660,0,0,0,394770425]⟩
def cliff (caps : List Rat) (op : BioOpSpec) (ray : FarkasCert) :=
  evaluateBioOpWithFarkas Lsphere caps op stocks7 [0,0,0,0,0,0,0] ray
example : cliff baselineCaps op2 shortRay = .infeasible ∧
    cliff rescueCaps op10 shortRay = .infeasible ∧
    cliff baselineCaps op2 ⟨shortRay.ray.dropLast⟩ = .indeterminate ∧
    cliff rescueCaps op10 ⟨shortRay.ray ++ [0]⟩ = .indeterminate := by decide +kernel

-- Other controls. Buffer equality closes a cap, excess total shares need not be invalid.
example : tightenBioCaps [0,1/200,1/400] (1/200) = [0,0,-1/400] ∧
    checkBioOpValid Lsphere [0,1/200] defaultBioOpSpec = true ∧
    checkBioOpValid Lsphere resilientCaps
      ⟨1000000000,0,{zeroBioMargins with marginProtShare := 9/10}⟩ = true ∧
    checkBioOpValid Lsphere resilientCaps (unbufferedOpSpec 2000 (999/1000)) = false := by
  decide +kernel

end RobustFormulation.Gate81
