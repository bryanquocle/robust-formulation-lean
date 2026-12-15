-- Phase 8 permanent regressions (audits/phase-8/Phase8-Spec-and-Handoff.md §2, Module 3).
-- Every numeric claim is kernel-checked (`decide +kernel`), kernel reduction only.
--
-- Architecture check: `RobustFormulation/BiosecurityRation.lean` imports only
-- `RobustFormulation.SlabCore` and `RobustFormulation.Checker`, and never names a meat, dairy or
-- CPG type. The Python suite (`Phase8Tests.test_bio_module_imports`) enforces the import list
-- and the banned identifiers textually.
import RobustFormulation.Phase8Witnesses

namespace RobustFormulation.Phase8Regressions
open RobustFormulation RobustFormulation.Phase8Witnesses

set_option maxHeartbeats 16000000

/-! ## Lot screening -/

/-- Wheat flour, the first frozen stock. -/
def wheat : BioCommodity := stocks7[0]'(by decide)

theorem wheat_valid : checkBioLineValid Lbio (wheat, 0) = true := by decide +kernel

/-- Residual `[1/2, 3/5]` leaves `sumHi = 1/2` below the proximate floors (`Σ lo = 87/100`). -/
def wheatEmptySlab : BioCommodity := { wheat with residual := ⟨1/2, 3/5⟩ }
theorem empty_slab_rejected :
    checkSlabBoxValid wheatEmptySlab.toSlabBox = false ∧
    checkBioLineValid Lbio (wheatEmptySlab, 0) = false := by
  decide +kernel

/-- Lysine `101 g/kg` exceeds `1000 · protein.lo = 100`. -/
def wheatLysine : BioCommodity := { wheat with lysine := ⟨2, 101⟩ }
theorem lysine_containment_rejected : checkBioCommodityValid Lbio wheatLysine = false := by
  decide +kernel

/-- Layer-1 quarantine edge: 21 ppb total aflatoxins is rejected, 20 ppb is accepted. -/
theorem aflatoxin_21_rejected :
    checkBioCommodityValid Lbio { wheat with aflatoxin := ⟨0, 21⟩ } = false ∧
    checkBioCommodityValid Lbio { wheat with aflatoxin := ⟨0, 20⟩ } = true := by
  decide +kernel

/-! ## `evaluateBioWithFarkas` length guards (a valid ray is supplied every time) -/

theorem farkas_baseline : evaluateBioWithFarkas Lbio shockCaps stocks7 [0, 0, 0, 0, 0, 0, 0] shockRay =
    .infeasible := shock_verdict
theorem farkas_extra_xs :
    evaluateBioWithFarkas Lbio shockCaps stocks7 [0, 0, 0, 0, 0, 0, 0, 0] shockRay = .invalid := by
  decide +kernel
theorem farkas_short_xs :
    evaluateBioWithFarkas Lbio shockCaps stocks7 [0, 0, 0, 0, 0, 0] shockRay = .invalid := by
  decide +kernel
theorem farkas_short_caps :
    evaluateBioWithFarkas Lbio (shockCaps.take 6) stocks7 [0, 0, 0, 0, 0, 0, 0] shockRay =
      .invalid := by
  decide +kernel
theorem farkas_long_caps :
    evaluateBioWithFarkas Lbio (shockCaps ++ [1]) stocks7 [0, 0, 0, 0, 0, 0, 0] shockRay =
      .invalid := by
  decide +kernel

/-! ## Compact Shock S1 ray: pure lysine -/

/-- `y_5 = 1` (lysine row), cap multipliers `y_11 = 12/5`, `y_12 = 9/5`, `y_13 = 15`,
    `y_17 = 36`: with lentils quarantined, wheat, maize, oil and the microbial chute cannot
    deliver 1.8 g lysine. -/
def compactShockRay : FarkasCert := ⟨[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 12/5, 9/5, 15, 0, 0, 0, 36]⟩

theorem compact_ray_checks :
    checkFarkasIneq (buildBioSlabLP Lbio shockCaps stocks7).m (buildBioSlabLP Lbio shockCaps stocks7).n
      (buildBioSlabLP Lbio shockCaps stocks7).A (buildBioSlabLP Lbio shockCaps stocks7).b
      compactShockRay = true := by
  decide +kernel
/-- `yᵀ A = 0` and `yᵀ b = 33/100` g lysine shortfall. -/
theorem compact_ray_values :
    allLt 7 (fun j => decide (vecMul 18 (Vec.ofList compactShockRay.ray)
      (buildBioSlabLP Lbio shockCaps stocks7).A j = 0)) = true ∧
    dot 18 (Vec.ofList compactShockRay.ray) (buildBioSlabLP Lbio shockCaps stocks7).b = 33/100 := by
  decide +kernel
theorem compact_ray_infeasible :
    ∀ x : Vec, ¬ BioSlabEndpoints Lbio shockCaps (bioRationOf stocks7 x) :=
  bioSlabLP_farkas_sound compact_ray_checks

/-! ## Case B and Case D -/

theorem caseB_nominal_fails_slab_survives :
    ¬ BioSlabCompliant Lbio baselineCaps nominalRation ∧
    BioSlabCompliant Lbio baselineCaps slabRation :=
  ⟨caseB_nominal_not_compliant, slabRation_compliant⟩

theorem caseD1_rejected_as_invalid :
    evaluateBio Lbio baselineCaps (bioRationOf stocksD1 (Vec.ofList caseD1)) = .invalid :=
  caseD1_invalid
theorem caseD2a_rows :
    (List.range 18).filter (fun i => !decide ((buildBioSlabLP Lbio baselineCaps stocks7).b i ≤
      mulVec (buildBioSlabLP Lbio baselineCaps stocks7).A 7 (Vec.ofList caseD2a) i)) =
      [2, 3, 5, 7, 8] := caseD2a_failed_rows
theorem caseD2b_rows :
    (List.range 18).filter (fun i => !decide ((buildBioSlabLP Lbio baselineCaps stocks7).b i ≤
      mulVec (buildBioSlabLP Lbio baselineCaps stocks7).A 7 (Vec.ofList caseD2b) i)) = [8] :=
  caseD2b_failed_rows

/-! ## Depot MassBox: closed bins, box floor, role order -/

/-- 0.1 kg of sugar through the closed sugar chute. -/
def sheetSugarOpen : List Rat := [51, 349, 688/5, 95/2, 1/10, 8/5, 0]
theorem closed_bin_rejected :
    evaluateBioDepotBatch Lbio baselineCaps stocks7 defaultBioDepot sheetSugarOpen = .invalid ∧
    evaluateDesignatedBioDepotBatch Lbio baselineCaps stocks7 defaultBioDepot sheetSugarOpen =
      .invalid := by
  decide +kernel

/-- Premix `0.01 kg < P τ = 0.02 kg`: a box corner would be a negative mass. -/
def sheetPremixLow : List Rat := [51, 349, 688/5, 95/2, 0, 1/100, 0]
theorem box_floor_rejected :
    evaluateBioDepotBatch Lbio baselineCaps stocks7 defaultBioDepot sheetPremixLow = .invalid := by
  decide +kernel

theorem depot_length_rejected :
    evaluateBioDepotBatch Lbio baselineCaps stocks7 defaultBioDepot (bioDepotSheet.take 6) =
      .invalid :=
  evaluateBioDepotBatch_length_mismatch _ _ _ _ _ (by decide)

/-- Wheat and cornmeal swapped (same caps and tolerances): the generic tier accepts the permuted
    sheet, the designated tier rejects the non-canonical role order. -/
def stocksSwapped : List BioCommodity := stocks7[1]'(by decide) :: wheat :: stocks7.drop 2
def sheetSwapped : List Rat := [349, 51, 688/5, 95/2, 0, 8/5, 0]
theorem permuted_roles :
    evaluateBioDepotBatch Lbio baselineCaps stocksSwapped defaultBioDepot sheetSwapped = .verified ∧
    evaluateDesignatedBioDepotBatch Lbio baselineCaps stocksSwapped defaultBioDepot sheetSwapped =
      .invalid := by
  decide +kernel

/-! ## Out-of-box wheat sensitivity (`1/28` kg per 1,000 rations) -/

/-- Daily DON (µg per person-day) of a 1,000-person-day weighing `m` (kg). -/
def depotDon (m : List Rat) : Rat :=
  vsum 7 (fun j => bRowOfFrom (fun _ s => s.don.hi) 0 stocks7 j * (Vec.ofList m j / 1000))

/-- The DON-worst corner of the depot box with wheat a further `δ` kg above it. -/
def wheatOver (δ : Rat) : List Rat := [52 + δ, 350, 693/5, 477/10, 0, 81/50, 0]

/-- +35 g of wheat beyond the box still meets 60 µg, +36 g does not, and `1/28` kg is exact. -/
theorem wheat_sensitivity :
    depotDon (wheatOver 0) = 5999/100 ∧ depotDon (wheatOver (35/1000)) ≤ 60 ∧
    60 < depotDon (wheatOver (36/1000)) ∧ depotDon (wheatOver (1/28)) = 60 := by
  decide +kernel

/-! ## Gate 3 remediation regressions (`P8-02a`, `P8-05`, `P8-06`, `P8-09`, `P8-10`) -/

namespace Phase8Gate3

/-- A 1,000-person-day weighing `m` (kg) over the stocks `ss`, as kg per person-day. -/
def g3RationOf (ss : List BioCommodity) (m : List Rat) : BioRation :=
  bioRationOf ss (fun j => Vec.ofList m j / 1000)

/-- Admissible lots at the protein-energy-share corner of the historical depot box. -/
def g3Lots : List BioNom := [
  ⟨⟨1/40,1/10,29/40,9/200,19/200⟩,3,0,2,160⟩,
  ⟨⟨23/500,17/250,37/50,6/125,9/100⟩,11/5,100,8,60⟩,
  ⟨⟨9/500,43/200,111/200,93/1000,17/200⟩,35/2,20,2,20⟩,
  ⟨⟨499/500,0,0,0,1/500⟩,0,9000,0,0⟩,
  ⟨⟨0,0,499/500,0,1/500⟩,0,0,0,0⟩,
  ⟨⟨0,0,12/25,0,1/20⟩,0,220000,0,0⟩,
  ⟨⟨3/40,29/50,17/100,3/50,9/200⟩,40,0,1,0⟩]

/-- The `corner 0` weighing of the historical depot box, with `oil` kg of extra oil. -/
def g3Corner (oil : Rat) : List Rat := [50, 350, 683/5, 477/10 + oil, 0, 81/50, 0]

/-- Realized value of the functional `k` at the corner lots. -/
def g3Amount (k : BioLinCoeff) (m : List Rat) : Rat :=
  bRealSum k (g3RationOf stocks7 m) (g3Lots.map (·.comp))

theorem g3_lots_admissible : checkNominalBioInSlab stocks7 g3Lots = true := by decide +kernel

/-- `P8-02a`: at 0 kcal/g fiber the corner meets the 10% protein energy share with `1/10000`
    kcal to spare; at the FAO FNP 77 factor (2 kcal/g = 2,000 kcal/kg) it fails. -/
theorem corner0_fiber_energy :
    g3Amount (bProtShareKWith (1/10) 0) (g3Corner 0) = 1/10000 ∧
    g3Amount (bProtShareKWith (1/10) 2000) (g3Corner 0) < 0 := by
  decide +kernel

/-- `P8-09`: `1/8982` kg of extra oil per 1,000 rations exhausts the protein-share margin;
    0.10 g still passes and 0.12 g fails. -/
theorem oil_protShare_margin :
    g3Amount (bProtShareK Lbio.minProtShare) (g3Corner (1/8982)) = 0 ∧
    0 < g3Amount (bProtShareK Lbio.minProtShare) (g3Corner (1/10000)) ∧
    g3Amount (bProtShareK Lbio.minProtShare) (g3Corner (12/100000)) < 0 := by
  decide +kernel

/-- Row 12, the cornmeal stock cap (`7/20` kg/person-day). -/
def g3CapRow : (Nat → BioCommodity → Rat) × Rat := bioRow Lbio baselineCaps 12

/-- Historical sheet with cornmeal at `350 + δ` kg (the top of its ±1 kg weighing box is 350). -/
def g3CornSheet (δ : Rat) : List Rat := [51, 350 + δ, 688/5, 95/2, 0, 8/5, 0]

/-- `P8-09`: 350 kg of cornmeal meets the cap exactly; 0.1 g more fails row 12. -/
theorem cornmeal_cap_margin :
    g3CapRow.2 = bIdxSumFrom g3CapRow.1 0 (g3RationOf stocks7 (g3CornSheet 0)) ∧
    bIdxSumFrom g3CapRow.1 0 (g3RationOf stocks7 (g3CornSheet (1/10000))) < g3CapRow.2 := by
  decide +kernel

/-! ### `P8-06`: an optimal scale certificate need not be deployable -/

def g3Toy : BioCommodity := nominalBioCommodity { wheat with costPerKg := 0 }
  ⟨⟨1/10,12/100,73/100,2/100,2/100⟩,5,1200,0,0⟩
def g3Pair : List BioCommodity := [g3Toy, { g3Toy with name := "second" }]
def g3TinyCaps : List Rat := [3/5, 1/1000]
def g3Device : BioDepotSpec := ⟨1000, [1/1000, 1/1000]⟩
def g3FreeCert : PrimalDualCert := ⟨[52/100, 0], List.replicate 13 0, 0, 0, 0⟩

theorem free_scale_not_deployable :
    checkBioScaleOptimal Lbio g3TinyCaps g3Pair g3Device g3FreeCert = true ∧
    checkBioScaleDeployable Lbio g3TinyCaps g3Pair g3Device g3FreeCert = false := by
  decide +kernel

/-! ### `P8-10`: lot compliance needs lot membership -/

def g3Weak : BioCommodity := { g3Toy with availCarb := ⟨0, 0⟩, residual := ⟨74/100, 74/100⟩ }
def g3Fake : List BioComp := [⟨1/10, 12/100, 73/100, 2/100, 2/100⟩]

theorem g3_fake_outside_slab : checkInBioSlab ⟨1/10, 12/100, 73/100, 2/100, 2/100⟩ g3Weak = false := by
  decide +kernel

theorem fake_lot_not_lot_compliant :
    ¬ BioSlabLotCompliant Lbio [1] [(g3Weak, 52/100)] g3Fake [5] [1200] [0] [0] := by
  intro h
  have hr := h.1
  simp only [RealizesBio, g3Fake, BioRealizesWith, and_true] at hr
  have hf := g3_fake_outside_slab
  rw [checkInBioSlab, decide_eq_false_iff_not] at hf
  exact hf hr

/-! ### `P8-05`: generic verdicts versus the designated scenario wrapper -/

def g3Pulse : BioCommodity := stocks7[2]'(by decide)
def g3Maize : BioCommodity := stocks7[1]'(by decide)
/-- Two lentil lots, each with its own positional cap. -/
def g3Dup : List BioCommodity := g3Pulse :: stocks7.tail
def g3DupMass : List Rat := [51, 349, 688/5, 50, 0, 8/5, 0]
/-- Lentils in the wheat position, dodging the Shock S1 legume quarantine. -/
def g3Perm : List BioCommodity := [g3Pulse, g3Maize, wheat] ++ stocks7.drop 3
def g3TestMass : List Rat := [190, 349, 0, 50, 0, 8/5, 0]

theorem dup_perm_designated_invalid :
    evaluateFrozenBioBenchmark (g3RationOf g3Dup g3DupMass) = .verified ∧
    evaluateDesignatedBioScenario Lbio baselineCaps (g3RationOf g3Dup g3DupMass) = .invalid ∧
    evaluateBio Lbio shockCaps (g3RationOf g3Perm g3TestMass) = .verified ∧
    evaluateDesignatedBioScenario Lbio shockCaps (g3RationOf g3Perm g3TestMass) = .invalid := by
  decide +kernel

end Phase8Gate3

end RobustFormulation.Phase8Regressions
