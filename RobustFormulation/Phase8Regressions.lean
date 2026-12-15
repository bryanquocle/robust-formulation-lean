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

end RobustFormulation.Phase8Regressions
