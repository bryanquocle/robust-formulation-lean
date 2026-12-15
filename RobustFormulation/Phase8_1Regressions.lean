-- Phase 8.1 permanent regressions (audits/phase-8-1/Phase8_1-Spec-and-Handoff.md §2, Module 3).
-- Every numeric claim is kernel-checked (`decide +kernel`), kernel reduction only.
--
-- Architecture check: `RobustFormulation/BioOperational.lean` imports only
-- `RobustFormulation.SlabCore`, `RobustFormulation.Checker` and
-- `RobustFormulation.BiosecurityRation`, and never names a meat, dairy, CPG or witness module.
-- The Python suite (`Phase8_1Tests.test_bio_op_module_imports`) enforces the import list and the
-- banned identifiers textually.
import RobustFormulation.Phase8Witnesses
import RobustFormulation.Phase8_1Witnesses

namespace RobustFormulation.Phase8_1Regressions
open RobustFormulation RobustFormulation.Phase8_1Witnesses

set_option maxHeartbeats 16000000

/-- The Phase 8.1 witness module re-emits exactly the frozen Phase 8 stocks. -/
theorem stocks_match_phase8 : Phase8Witnesses.stocks7 = stocks7 := by decide +kernel

/-! ## Invalid operational specs are rejected -/

theorem default_spec_valid : checkBioOpSpecValid defaultBioOpSpec = true := by decide +kernel

/-- `δ_p = 1` (a portion could be empty), `δ_p = -1` and `fibMax = -1` are rejected. -/
theorem bad_specs_rejected :
    checkBioOpSpecValid ⟨2000, 1, zeroBioMargins⟩ = false ∧
    checkBioOpSpecValid ⟨2000, -1, zeroBioMargins⟩ = false ∧
    checkBioOpSpecValid ⟨-1, 1/20, zeroBioMargins⟩ = false := by
  decide +kernel

/-- Each negative guardband is rejected. -/
theorem negative_margins_rejected :
    checkBioMarginsValid { defaultBioMargins with marginKcal := -1 } = false ∧
    checkBioMarginsValid { defaultBioMargins with marginProtShare := -1/200 } = false ∧
    checkBioMarginsValid { defaultBioMargins with marginFatShare := -1/200 } = false ∧
    checkBioMarginsValid { defaultBioMargins with marginLysineG := -1 } = false ∧
    checkBioMarginsValid { defaultBioMargins with marginVitAUg := -1 } = false ∧
    checkBioMarginsValid { defaultBioMargins with marginDonUg := -1 } = false ∧
    checkBioMarginsValid { defaultBioMargins with marginCapKg := -1 } = false := by
  decide +kernel

/-- A DON guardband above the PMTDI makes the tightened ceiling negative. -/
theorem don_margin_above_limit_rejected :
    checkBioOpValid Lsphere resilientCaps
      { defaultBioOpSpec with margins := { defaultBioMargins with marginDonUg := 61 } } = false := by
  decide +kernel

/-! ## Cap buffer: never a silent clamp -/

/-- Microbial-protein cap `1/400 kg` below the `1/200 kg` buffer. -/
def thinCaps : List Rat := [7/20, 7/20, 3/20, 2/25, 1/20, 1/100, 1/400]

theorem cap_buffer_no_clamp :
    tightenBioCaps [1/400, 0, 7/20] (1/200) = [-1/400, 0, 69/200] ∧
    checkBioCapsValid (tightenBioCaps thinCaps (1/200)) = false ∧
    checkBioOpValid Lsphere thinCaps defaultBioOpSpec = false := by
  decide +kernel

theorem cap_buffer_invalid_verdict :
    evaluateBioOp Lsphere thinCaps defaultBioOpSpec
      (bioRationOf stocks7 (Vec.ofList opScaleCert.primal)) = .invalid := by
  decide +kernel

theorem cap_buffer_depot_invalid :
    evaluateBioOpDepotBatch Lsphere thinCaps defaultBioOpSpec stocks7 resilientDepot
      opGuardDepotSheet = .invalid := by
  decide +kernel

/-! ## `evaluateBioOpWithFarkas` length guards (a valid ray is supplied every time) -/

theorem farkas_op_baseline :
    evaluateBioOpWithFarkas Lsphere baselineCaps op2 stocks7 [0, 0, 0, 0, 0, 0, 0]
      baselineCliffRay = .infeasible := baseline_cliff_verdict
theorem farkas_op_long_xs :
    evaluateBioOpWithFarkas Lsphere baselineCaps op2 stocks7 [0, 0, 0, 0, 0, 0, 0, 0]
      baselineCliffRay = .invalid := by
  decide +kernel
theorem farkas_op_short_xs :
    evaluateBioOpWithFarkas Lsphere baselineCaps op2 stocks7 [0, 0, 0, 0, 0, 0]
      baselineCliffRay = .invalid := by
  decide +kernel
theorem farkas_op_short_caps :
    evaluateBioOpWithFarkas Lsphere (baselineCaps.take 6) op2 stocks7 [0, 0, 0, 0, 0, 0, 0]
      baselineCliffRay = .invalid := by
  decide +kernel
theorem farkas_op_long_caps :
    evaluateBioOpWithFarkas Lsphere (baselineCaps ++ [1]) op2 stocks7 [0, 0, 0, 0, 0, 0, 0]
      baselineCliffRay = .invalid := by
  decide +kernel

/-! ## The feasibility cliffs -/

/-- Baseline stocks: infeasible at `±2%`, though feasible at `±0%` (`fib_optimal`). -/
theorem baseline_cliff :
    (∀ x : Vec, ¬ BioOpEndpoints Lsphere baselineCaps op2 (bioRationOf stocks7 x)) ∧
    checkBioOpSlabOptimal Lsphere baselineCaps fibOp stocks7 fibCert = true :=
  ⟨baseline_cliff_no_ration, fib_optimal⟩

/-- Rescue stocks: feasible at `±5%`, infeasible at `±10%`. -/
theorem rescue_cliff :
    checkBioOpSlabOptimal Lsphere rescueCaps op5 stocks7 rescue5Cert = true ∧
    ∀ x : Vec, ¬ BioOpEndpoints Lsphere rescueCaps op10 (bioRationOf stocks7 x) :=
  ⟨rescue5_optimal, rescue_cliff_no_ration⟩

/-! ## The Phase 8 Sphere sheet versus the guardbanded sheet -/

/-- The Phase 8 Sphere 2018 sheet is not a `±5%` + fiber `[0, 2000]` sheet on its own depot. -/
theorem phase8_sphere_sheet_indeterminate :
    evaluateBioOpDepotBatch Lsphere baselineCaps op5 stocks7 defaultBioDepot
      Phase8Witnesses.sphereDepotSheet = .indeterminate := by
  decide +kernel

/-- The guardbanded sheet passes all three tiers. -/
theorem op_guard_sheet_all_tiers :
    evaluateBioOpDepotBatch Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot
      opGuardDepotSheet = .verified ∧
    evaluateDesignatedOpDepotBatch Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot
      opGuardDepotSheet = .verified ∧
    evaluateFrozenOpDepotSheet opGuardDepotSheet = .verified :=
  ⟨op_depot_generic_verified, op_depot_designated_verified, frozen_op_depot_verified⟩

/-- It also clears the **statutory** `±5%` profile on the same depot with no guardbands. -/
theorem op_guard_sheet_unbuffered :
    evaluateBioOpDepotBatch Lsphere resilientCaps op5 stocks7 resilientDepot opGuardDepotSheet =
      .verified := by
  decide +kernel

/-- **Extreme corners.** For every weighing in the box, every lot and every trace, the statutory
    unbuffered profile (`op5`) holds both at fiber `0 kcal/g` with a `95%` portion and at fiber
    `2 kcal/g` with a `105%` portion. Derived from `op_guard_depot_sound` by guardband
    monotonicity (`bioOp_unbuffered_of`). -/
theorem op_guard_unbuffered_corners :
    ∀ m : Vec, (∀ j < stocks7.length,
        Vec.ofList opGuardDepotSheet j - resilientDepot.batchPersons * Vec.ofList resilientDepot.taus j ≤
          m j ∧
        m j ≤ Vec.ofList opGuardDepotSheet j +
          resilientDepot.batchPersons * Vec.ofList resilientDepot.taus j) →
      ∀ r lys vitA afl don,
        RealizesBio (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons)) r →
        RealizesTr (·.lysine) (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons)) lys →
        RealizesTr (·.vitA) (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons)) vitA →
        RealizesTr (·.aflatoxin) (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons))
          afl →
        RealizesTr (·.don) (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons)) don →
        BioPortionCompliant Lsphere resilientCaps op5
            (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons)) r lys vitA afl don
            0 (19/20) ∧
        BioPortionCompliant Lsphere resilientCaps op5
            (bioRationOf stocks7 (fun j => m j / resilientDepot.batchPersons)) r lys vitA afl don
            2000 (21/20) := by
  intro m hm r lys vitA afl don hr hl hv ha hd
  have hlim : checkBioLimitsValid Lsphere = true := by decide +kernel
  have hc := bioOp_unbuffered_of hlim default_spec_valid (op_guard_depot_sound m hm)
  exact ⟨hc r lys vitA afl don 0 (19/20) hr hl hv ha hd (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    hc r lys vitA afl don 2000 (21/20) hr hl hv ha hd (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

/-! ## Designation and grid guards -/

/-- The designated tier binds the guardbanded spec: the unbuffered `op5` is `.invalid` there. -/
theorem designated_rejects_unbuffered_spec :
    evaluateDesignatedOpDepotBatch Lsphere resilientCaps op5 stocks7 resilientDepot
      opGuardDepotSheet = .invalid := by
  decide +kernel

/-- Baseline caps, the Phase 8 depot or an off-grid mass are `.invalid` at Tier 2. -/
theorem designated_guards :
    evaluateDesignatedOpDepotBatch Lsphere baselineCaps defaultBioOpSpec stocks7 resilientDepot
      opGuardDepotSheet = .invalid ∧
    evaluateDesignatedOpDepotBatch Lsphere resilientCaps defaultBioOpSpec stocks7 defaultBioDepot
      opGuardDepotSheet = .invalid ∧
    evaluateDesignatedOpDepotBatch Lsphere resilientCaps defaultBioOpSpec stocks7 resilientDepot
      [63/2, 3439/10, 14391/100, 318/5, 0, 17/10, 161/10] = .invalid := by
  decide +kernel

theorem frozen_length_invalid :
    evaluateFrozenOpDepotSheet (opGuardDepotSheet ++ [0]) = .invalid := by
  decide +kernel

/-- Guardband order: the unbuffered `±5%` spec sits below the default spec. -/
theorem op5_le_default : op5.Le defaultBioOpSpec := by
  unfold BioOpSpec.Le BioMargins.Le; decide +kernel

end RobustFormulation.Phase8_1Regressions
