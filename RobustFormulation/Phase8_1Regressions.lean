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

/-- It also clears the **unbuffered Sphere 2018 planning profile** (`±5%`) on the same depot
    with no guardbands. -/
theorem op_guard_sheet_unbuffered :
    evaluateBioOpDepotBatch Lsphere resilientCaps op5 stocks7 resilientDepot opGuardDepotSheet =
      .verified := by
  decide +kernel

/-- **Extreme corners.** For every weighing in the box, every lot and every trace, the
    unbuffered Sphere 2018 planning profile (`op5`) holds both at fiber `0 kcal/g` with a `95%` portion and at fiber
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

/-! ## Gate 3 remediation regressions (`audits/phase-8-1/Phase8_1-Gemini-Adjudication.md`)

Kernel-level counterparts of the Gate 3 findings. Lean was already sound on every one of them;
these theorems pin the exact behavior the Python pipeline must now mirror. -/

namespace Phase8_1Gate3

/-! ### `P81-01`: a donated reserve changes the optimum, not the scale tolerances -/

/-- The frozen stocks with the microbial protein donated (`costPerKg := 0`). -/
def donatedStocks : List BioCommodity := stocks7.map fun s =>
  if s.name = "microbial_protein" then { s with costPerKg := 0 } else s

/-- The exact optimum of the resilient `±5%` scale LP on `donatedStocks`: lentils (bin 2) drop
    to `0 < τ₂ = 1/1000`. -/
def donationCert : PrimalDualCert :=
  ⟨[44285107/752400000, 349/1000, 0, 399/5000, 0, 4847/4750000, 299/5000],
   [0, 0, 1/5760, 0, 0, 0, 17/153600, 0, 0, 0, 0, 0, 16741/115200, 0, 1729/3840, 0, 0, 223/384],
   90011591/273600000, 90011591/273600000, 0⟩

/-- Optimal but **not** deployable, and its scaled sheet is `.invalid`: exactly the case the
    Python pipeline must refuse to emit as `res5_scale_deployable` (`ValueError` naming
    `res5_scale` and bin 2). -/
theorem donated_optimal_not_deployable :
    checkBioOpScaleOptimal Lsphere resilientCaps op5 donatedStocks resilientDepot
      donationCert = true ∧
    checkBioOpScaleDeployable Lsphere resilientCaps op5 donatedStocks resilientDepot
      donationCert = false ∧
    evaluateBioOpDepotBatch Lsphere resilientCaps op5 donatedStocks resilientDepot
      (bioScaleSheet resilientDepot 7 donationCert) = .invalid := by
  decide +kernel

/-! ### `P81-02`: exact energy guardband boundary (no float rounding in the kernel) -/

/-- Worst-corner slack of the guardbanded sheet on row `i` under spec `o`. -/
def sheetSlack (o : BioOpSpec) (i : Nat) : Rat :=
  bioOpDepotSlack Lsphere resilientCaps o stocks7 resilientDepot opGuardDepotSheet i

/-- `defaultBioOpSpec` with energy guardband `marginKcal := k`. -/
def kcalSpec (k : Rat) : BioOpSpec :=
  { defaultBioOpSpec with margins := { defaultBioMargins with marginKcal := k } }

/-- At `marginKcal = 25.247755` the energy row is exactly tight (`.verified`); `10⁻¹⁶` more
    leaves slack `-1/9500000000000000` (`.indeterminate`). A binary64 `2100.0` limit would round
    that `10⁻¹⁶` away. -/
theorem kcal_margin_exact_boundary :
    sheetSlack (kcalSpec (25247755/1000000)) 2 = 0 ∧
    evaluateBioOpDepotBatch Lsphere resilientCaps (kcalSpec (25247755/1000000)) stocks7
      resilientDepot opGuardDepotSheet = .verified ∧
    sheetSlack (kcalSpec (25247755/1000000 + 1/10000000000000000)) 2 = -1/9500000000000000 ∧
    evaluateBioOpDepotBatch Lsphere resilientCaps
      (kcalSpec (25247755/1000000 + 1/10000000000000000)) stocks7 resilientDepot
      opGuardDepotSheet = .indeterminate := by
  decide +kernel

/-! ### `P81-03`: shape, stock validity and sign precede any certificate -/

/-- Empty caps make the configuration invalid, so a valid scale certificate is not deployable. -/
theorem scale_deployable_rejects_empty_caps :
    checkBioOpScaleDeployable Lsphere [] defaultBioOpSpec stocks7 resilientDepot
      opScaleCert = false := by
  decide +kernel

/-- A negative amount (`-1 mg` sugar) is `.invalid`, never diagnosed row by row. -/
theorem negative_amount_invalid :
    evaluateBioOp Lsphere resilientCaps defaultBioOpSpec
      (bioRationOf stocks7 (Vec.ofList [315/10000, 3439/10000, 1439/10000, 636/10000, -1/1000000,
        17/10000, 161/10000])) = .invalid := by
  decide +kernel

/-! ### `P81-05`: exact one-axis survival boundaries of the guardbanded sheet

Headroom of `opGuardDepotSheet`, changing one uncertainty axis at a time. Guarded profile:
portions up to `±679/13571` (≈ ±5.003316%, DON binds) and tolerances up to `609883/607602 τ`
(≈ 1.003754×, row 3 protein share binds). Unbuffered Sphere 2018 planning profile (`op5`):
portions up to `±1371029/22371029` (≈ ±6.128592%) and tolerances up to `7288245/2238694 τ`
(≈ 3.255579×, energy binds). Each boundary passes and `10⁻⁷` beyond it fails. All of it rests
on homogeneous batch mixing (see `BioOperational`). -/

/-- Tier 1 acceptance of the guardbanded sheet under spec `o` and depot `d`. -/
def sheetPasses (o : BioOpSpec) (d : BioDepotSpec := resilientDepot) : Bool :=
  checkBioOpDepotBatch Lsphere resilientCaps o stocks7 d opGuardDepotSheet

/-- `resilientDepot` with every tolerance scaled by `q`. -/
def widerDepot (q : Rat) : BioDepotSpec :=
  { resilientDepot with taus := resilientDepot.taus.map (· * q) }

theorem guarded_portion_boundary :
    sheetSlack defaultBioOpSpec 3 = 2281/500000 ∧ sheetSlack defaultBioOpSpec 8 = 3/1750 ∧
    sheetPasses { defaultBioOpSpec with deltaP := 679/13571 } = true ∧
    sheetPasses { defaultBioOpSpec with deltaP := 679/13571 + 1/10000000 } = false := by
  decide +kernel

theorem unbuffered_portion_boundary :
    sheetPasses (unbufferedOpSpec 2000 (1371029/22371029)) = true ∧
    sheetPasses (unbufferedOpSpec 2000 (1371029/22371029 + 1/10000000)) = false := by
  decide +kernel

theorem guarded_tolerance_boundary :
    sheetPasses defaultBioOpSpec (widerDepot (609883/607602)) = true ∧
    sheetPasses defaultBioOpSpec (widerDepot (609883/607602 + 1/10000000)) = false := by
  decide +kernel

theorem unbuffered_tolerance_boundary :
    sheetPasses op5 (widerDepot (7288245/2238694)) = true ∧
    sheetPasses op5 (widerDepot (7288245/2238694 + 1/10000000)) = false := by
  decide +kernel

/-! ### `P81-08`: one compact six-row Farkas ray certifies both cliffs

The published 8-row HiGHS rays (`baselineCliffRay`, `rescueCliffRay`) are unchanged. `±2%` and
`±10%` are tested infeasible points beyond the exact cliffs (≈ 1.784593% for baseline caps,
≈ 9.859634% for rescue caps), not the breakpoints themselves. -/

/-- Rows `[2, 3, 8, 12, 13, 17]`: energy, protein share, DON, lentil, oil and premix caps. -/
def shortRay : FarkasCert :=
  ⟨[0, 0, 17465, 173600, 0, 0, 0, 0, 221474, 0, 0, 0, 14098310, 129153660, 0, 0, 0, 394770425]⟩

theorem short_ray_rows :
    (List.range 18).filter (fun i => shortRay.ray.getD i 0 ≠ 0) = [2, 3, 8, 12, 13, 17] := by
  decide +kernel

theorem short_ray_both_cliffs :
    evaluateBioOpWithFarkas Lsphere baselineCaps op2 stocks7 [0, 0, 0, 0, 0, 0, 0] shortRay =
      .infeasible ∧
    evaluateBioOpWithFarkas Lsphere rescueCaps op10 stocks7 [0, 0, 0, 0, 0, 0, 0] shortRay =
      .infeasible := by
  decide +kernel

/-- Length guard: a 17- or 19-entry ray is never accepted. -/
theorem short_ray_length_guard :
    evaluateBioOpWithFarkas Lsphere baselineCaps op2 stocks7 [0, 0, 0, 0, 0, 0, 0]
      ⟨shortRay.ray.dropLast⟩ = .indeterminate ∧
    evaluateBioOpWithFarkas Lsphere rescueCaps op10 stocks7 [0, 0, 0, 0, 0, 0, 0]
      ⟨shortRay.ray ++ [0]⟩ = .indeterminate := by
  decide +kernel

end Phase8_1Gate3

end RobustFormulation.Phase8_1Regressions
