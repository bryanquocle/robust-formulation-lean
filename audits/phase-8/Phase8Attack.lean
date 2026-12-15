import RobustFormulation.Phase8Regressions

namespace RobustFormulation.GateEight
open Phase8Witnesses
set_option maxHeartbeats 16000000

def wheat := stocks7[0]'(by decide)
def maize := stocks7[1]'(by decide)
def pulse := stocks7[2]'(by decide)
def ration (ss : List BioCommodity) (m : List Rat) :=
  bioRationOf ss (fun j => Vec.ofList m j / 1000)
def dep (ss : List BioCommodity) (m : List Rat) :=
  evaluateBioDepotBatch Lbio baselineCaps ss defaultBioDepot m
def des (ss : List BioCommodity) (m : List Rat) :=
  evaluateDesignatedBioDepotBatch Lbio baselineCaps ss defaultBioDepot m
def within (m : List Rat) := m.length == 7 && allLt 7 fun j =>
  decide (qabs (Vec.ofList m j - Vec.ofList bioDepotSheet j) ≤
    1000 * Vec.ofList defaultBioDepot.taus j)

-- P8-01. The handbook's Appendix 6 value versus the implemented project floor.
def sphere := { Lbio with minVitAUg := 550 }
def low : List Rat := [50,348,683/5,473/10,0,79/50,0]
def aFloor (m : List Rat) := bLinSum (fun s => s.vitA.lo) (ration stocks7 m)
example : evaluateFrozenBioDepotSheet bioDepotSheet = .verified ∧ within low = true ∧
    aFloor low = 25509/50 ∧ aFloor bioDepotSheet = 12861/25 ∧
    aFloor low < sphere.minVitAUg ∧
    evaluateBioDepotBatch sphere baselineCaps stocks7 defaultBioDepot bioDepotSheet =
      .indeterminate ∧
    aFloor low * (98/100) < Lbio.minVitAUg := by decide +kernel

-- P8-02. Actual jointly realizable row-3 minimizing lot, not independent nutrient extremes.
def lots : List BioNom := [
  ⟨⟨1/40,1/10,29/40,9/200,19/200⟩,3,0,2,160⟩,
  ⟨⟨23/500,17/250,37/50,6/125,9/100⟩,11/5,100,8,60⟩,
  ⟨⟨9/500,43/200,111/200,93/1000,17/200⟩,35/2,20,2,20⟩,
  ⟨⟨499/500,0,0,0,1/500⟩,0,9000,0,0⟩,
  ⟨⟨0,0,499/500,0,1/500⟩,0,0,0,0⟩,
  ⟨⟨0,0,12/25,0,1/20⟩,0,220000,0,0⟩,
  ⟨⟨3/40,29/50,17/100,3/50,9/200⟩,40,0,1,0⟩]
def corner (oil : Rat) : List Rat := [50,350,683/5,477/10+oil,0,81/50,0]
def amount (k : BioLinCoeff) (m : List Rat) :=
  bRealSum k (ration stocks7 m) (lots.map (·.comp))
def share (m : List Rat) := amount (bProtShareK Lbio.minProtShare) m
def fiberK : BioLinCoeff := ⟨0,0,0,1,0⟩
def rowSlack (i : Nat) :=
  let row := bioRow Lbio baselineCaps i
  vsum 7 (fun j => bRowOfFrom row.1 0 stocks7 j * Vec.ofList bioDepotSheet j / 1000) -
    bioScaleRhs Lbio baselineCaps stocks7 defaultBioDepot.taus i
example : checkNominalBioInSlab stocks7 lots = true ∧ within (corner 0) = true ∧
    rowSlack 3 = 1/10000 ∧ share (corner 0) = rowSlack 3 ∧
    amount fiberK (corner 0) = 158769/5000000 ∧
    4000 * amount bProteinK (corner 0) <
      (amount bKcalK (corner 0) + 2000 * amount fiberK (corner 0)) / 10 := by decide +kernel

-- P8-03. Protective interpretation of the existing DON and resource budgets.
example : rowSlack 8 = 1/100 ∧ rowSlack 12 = 0 ∧
    (5999/100 : Rat) / 55 > 1 ∧ (5999/100 : Rat) + 1/50 > Lbio.maxDonUg ∧
    (5999/100 : Rat) * (1001/1000) > Lbio.maxDonUg := by decide +kernel

-- P8-04. An LP using all-zero caps cannot have the intended feasible set.
def zeros : List Rat := List.replicate 7 0
example : evaluateFrozenBioBenchmark (ration stocks7 bioDepotSheet) = .verified ∧
    evaluateBio Lbio zeros (ration stocks7 bioDepotSheet) = .indeterminate ∧
    evaluateBioWithFarkas Lbio baselineCaps stocks7
      (bioDepotSheet.map (· / 1000) ++ [1]) shockRay = .invalid ∧
    evaluateBioWithFarkas Lbio baselineCaps.tail stocks7 slabCert.primal shockRay =
      .invalid := by decide +kernel

-- P8-05. Same label twice, each receiving a separate positional stock budget.
def dup := pulse :: stocks7.tail
def dupMass : List Rat := [51,349,688/5,50,0,8/5,0]
def perm := [pulse,maize,wheat] ++ stocks7.drop 3
def testMass : List Rat := [190,349,0,50,0,8/5,0]
example : dep dup dupMass = .verified ∧ des dup dupMass = .invalid ∧
    evaluateFrozenBioBenchmark (ration dup dupMass) = .verified ∧
    bRoleSum .legumePulse (ration dup dupMass) = 943/5000 ∧
    943/5000 > (baselineCaps[2]'(by decide)) ∧
    evaluateBio Lbio shockCaps (ration perm testMass) = .verified ∧
    evaluateBioWithFarkas Lbio shockCaps stocks7 slabCert.primal shockRay = .infeasible := by
  decide +kernel

-- P8-06. A generic scale optimum may have no corresponding exact nonnegative depot box.
def toy : BioCommodity := nominalBioCommodity { wheat with costPerKg := 0 }
  ⟨⟨1/10,12/100,73/100,2/100,2/100⟩,5,1200,0,0⟩
def pair := [toy,{ toy with name := "second" }]
def tinyCaps : List Rat := [3/5,1/1000]
def device : BioDepotSpec := ⟨1000,[1/1000,1/1000]⟩
def freeCert : PrimalDualCert := ⟨[52/100,0],List.replicate 13 0,0,0,0⟩
example : checkBioScaleOptimal Lbio tinyCaps pair device freeCert = true ∧
    bioScaleRhs Lbio tinyCaps pair device.taus 12 = 0 ∧
    evaluateBioDepotBatch Lbio tinyCaps pair device [520,0] = .invalid ∧
    evaluateBioDepotBatch Lbio tinyCaps pair device [520,1] = .indeterminate := by decide +kernel
example (x : Rat) : ¬ (1/1000 ≤ x ∧ x + 1/1000 ≤ 1/1000) := by grind

-- P8-07. Nonzero ration mass does not force positive energy for custom limits.
def ash := nominalBioCommodity wheat ⟨⟨0,0,0,0,0⟩,0,0,0,0⟩
def nullLimits := { Lbio with minKcal := 0, minLysineG := 0, minVitAUg := 0 }
example : evaluateBio nullLimits [1] [(ash,1/2)] = .verified ∧
    bKcalK.bSlabUpper ash = 0 ∧
    evaluateBio Lbio [1] [(ash,1/2)] = .indeterminate ∧
    evaluateBio { Lbio with minKcal := -1 } [1] [(ash,1/2)] = .invalid := by decide +kernel

-- P8-08. Existing lot guards reject the bundled negative control even at zero allocation.
example : checkBioCommodityValid Lbio cornmealD1 = false ∧
    evaluateBio Lbio baselineCaps (bioRationOf stocksD1 (Vec.ofList zeros)) = .invalid ∧
    checkBioCommodityValid Lbio { wheat with lysine := ⟨0,100⟩ } = true ∧
    checkBioCommodityValid Lbio { wheat with lysine := ⟨0,10001/100⟩ } = false := by decide +kernel

-- P8-09. One-at-a-time sensitivity beyond the declared error box.
def maizeExtra : List Rat := [50,350001/1000,683/5,477/10,0,81/50,0]
example : share (corner (1/8982)) = 0 ∧ share (corner (1/10000)) > 0 ∧
    share (corner (12/100000)) < 0 ∧ within (corner (12/100000)) = false ∧
    within maizeExtra = false ∧ bWeightAt (ration stocks7 maizeExtra) 1 > 7/20 ∧
    rowSlack 2 = 703/5000 ∧ (10500703/5000 : Rat) * (999/1000) < 2100 ∧
    share (corner 0) - (350/1000) * 3600 * (1/1000000) < 0 := by decide +kernel

-- P8-10. Standalone BioCompliant takes proximate realization as an external premise.
def weakFood := { toy with availCarb := ⟨0,0⟩, residual := ⟨74/100,74/100⟩ }
def fake : List BioComp := [⟨1/10,12/100,73/100,2/100,2/100⟩]
def one : BioRation := [(weakFood,52/100)]
example : BioCompliant Lbio [1] one fake [5] [1200] [0] [0] := by
  refine ⟨?_, ?_, by decide +kernel, ?_, ?_⟩
  · simp only [BioWeightsNonneg, one, List.mem_singleton, forall_eq]
    decide +kernel
  · simp only [one, List.mem_singleton, forall_eq]
    decide +kernel
  · intro j hj
    have h : j = 0 := by simp at hj; omega
    subst j
    decide +kernel
  · simp only [one, RealizesTr, inInterval]
    decide +kernel
example : checkInBioSlab (fake[0]'(by decide)) weakFood = false ∧
    evaluateBio Lbio [1] one = .indeterminate := by decide +kernel

-- P8-11. The invisible variation selector survives both runtime trim and CSV validation.
def aliasStock := { wheat with name := "\ufe0f" } :: stocks7.tail
example : des aliasStock bioDepotSheet = .verified ∧ aliasStock ≠ stocks7 := by decide +kernel

-- P8-12. Role-based sugar and trace scope.
example : evaluateBio Lbio [1] [(toy,52/100)] = .verified ∧
    bRoleSum .sugarStaple [(toy,52/100)] = 0 ∧
    (52/100 : Rat) * (12/100) * 4000 > (52/100) * 4300 / 10 ∧
    checkBioCommodityValid Lbio { toy with vitA := ⟨0,400000⟩ } = true := by decide +kernel

-- Controls: bounds, closed rows, fractional resizing, finite vectors, PoR and Farkas binding.
def alt : List Rat := bioDepotSheet.set 2 (1377/10)
def off : List Rat := bioDepotSheet.set 2 (13761/100)
def small := { defaultBioDepot with batchPersons := 100 }
def badN := { nomsBio[0]'(by decide) with lysine := 4 } :: nomsBio.tail
example : bioScaleRhs Lbio baselineCaps stocks7 defaultBioDepot.taus 15 = 0 ∧
    bioScaleRhs Lbio baselineCaps stocks7 defaultBioDepot.taus 17 = 0 ∧
    evaluateFrozenBioDepotSheet (bioDepotSheet.set 4 (1/10)) = .invalid ∧
    evaluateFrozenBioDepotSheet (bioDepotSheet.set 6 (1/10)) = .invalid ∧
    evaluateFrozenBioDepotSheet alt = .verified ∧ dep stocks7 off = .verified ∧
    evaluateFrozenBioDepotSheet off = .invalid := by decide +kernel
example : evaluateBioDepotBatch Lbio baselineCaps stocks7 small (bioDepotSheet.map (· / 10)) =
      .verified ∧ evaluateDesignatedBioDepotBatch Lbio baselineCaps stocks7 small
      (bioDepotSheet.map (· / 10)) = .invalid ∧
    evaluateDesignatedBioDepotBatch Lbio rescueCaps stocks7 defaultBioDepot bioDepotSheet =
      .invalid ∧
    evaluateBioWithFarkas Lbio shockCaps stocks7 zeros ⟨shockRay.ray.tail⟩ = .indeterminate ∧
    evaluateBioWithFarkas Lbio (shockCaps.set 0 (-1)) stocks7 zeros shockRay = .invalid ∧
    checkNominalBioInSlab stocks7 badN = false ∧
    checkDesignatedBioPoR slabCert { nominalCert with epsilon := 1 } = false := by decide +kernel

-- Certificate tied to the accidentally empty inventory, not to baselineCaps.
def emptyRay : FarkasCert := ⟨[0,1,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1]⟩
example : evaluateBioWithFarkas Lbio zeros stocks7 zeros emptyRay = .infeasible ∧
    evaluateBioWithFarkas Lbio baselineCaps stocks7 zeros emptyRay = .indeterminate := by
  decide +kernel

-- A one-ppm absolute protein fraction shortfall offset by fiber keeps closure.
def maizeLot := (lots[1]'(by decide)).comp
def less := { maizeLot with protein := maizeLot.protein - 1/1000000,
                              fiber := maizeLot.fiber + 1/1000000 }
example : bioSum less = bioSum maizeLot ∧ checkInBioSlab less maize = false ∧
    bRealSum (bProtShareK (1/10)) (ration stocks7 (corner 0))
      ((lots.map (·.comp)).set 1 less) < 0 ∧
    amount bKcalK (corner 0) = 2326759/1000 ∧
    amount bProteinK (corner 0) = 58169/1000000 := by decide +kernel

-- Background budget and minimum-energy corner apply to average portions.
example : rowSlack 5 = 4977/5000 ∧ rowSlack 6 = 509/50 ∧
    (10500703/5000 : Rat) * (999/1000) < 2100 ∧
    ((999 : Rat)/1000 + 1001/1000) / 2 = 1 ∧
    (280000 : Rat) * 1/1000000000 < 3/10000 := by decide +kernel

end RobustFormulation.GateEight
