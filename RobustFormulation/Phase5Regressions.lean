-- Phase 5 permanent regressions (audits/phase-5/Phase5-Spec-and-Handoff.md §4).
-- Every numeric claim is kernel-checked (`decide +kernel`), kernel reduction only.
import RobustFormulation.Phase5Witnesses
import RobustFormulation.Phase4Regressions

namespace RobustFormulation.Phase5Regressions
open RobustFormulation RobustFormulation.Witnesses RobustFormulation.Phase4Witnesses
open RobustFormulation.Phase5Witnesses

set_option maxHeartbeats 16000000

/-! ## 1. Non-emptiness reject

Beef moisture lowered to `[0.50, 0.55]` with `r = [0, 0.01]`: the COA box is still valid
(`lo ≤ hi`, coupled-valid), but `∑ hi = 0.22 + 0.55 + 0.18 + 0 = 0.95 < 0.99 = 1 - r.hi`,
so the slab is empty and only the slab guard rejects it. (DECISIONS: the handoff's
`moisture.hi = 0.55` alone would also break `lo ≤ hi`, which would not isolate the guard.) -/

def emptyBeef : SlabIngredientBox :=
  { ing := ⟨"beef_80_20", .skeletalMeat, .group1, ⟨9/50, 11/50⟩, ⟨50/100, 55/100⟩, ⟨4/25, 9/50⟩,
      ⟨0, 0⟩, 31/5⟩,
    residual := ⟨0, 1/100⟩ }

def emptyIngs : List SlabIngredientBox := emptyBeef :: ings5.tail

theorem empty_box_coupled_valid : checkCoupledLineValid (emptyBeef.ing, 1) = true := by
  decide +kernel
theorem empty_slab_rejected : checkSlabBoxValid emptyBeef.toSlabBox = false := by decide +kernel
theorem empty_slab_invalid :
    evaluateFrozenSlabBenchmark (slabBlendOf emptyIngs (Vec.ofList slabCert.primal)) = .invalid := by
  decide +kernel

/-! ## 2. P4-06 universal exactness: the Phase 4 `salty` box now gives exactly 9/5 -/

def saltySlab : SlabIngredientBox := ⟨Phase4Gate3.salty, ⟨0, 1⟩⟩

theorem p506_salty_slabUpper : LinCoeff.slabUpper ⟨0, 0, 0, 2⟩ saltySlab = 9/5 := by
  decide +kernel
/-- The Phase 4 bound was 19/10; the 1/10 gap is gone. -/
theorem p506_gap_closed :
    LinCoeff.coupledUpper ⟨0, 0, 0, 2⟩ Phase4Gate3.salty - LinCoeff.slabUpper ⟨0, 0, 0, 2⟩ saltySlab
      = 1/10 := by
  decide +kernel

/-! ## 3. Separation (restated for the regression suite) -/

theorem sep_slab : evaluateFrozenSlabBenchmark slabBlend = .verified := separation_slab_verified
theorem sep_coupled : evaluateFrozenCoupledBenchmark slabBlend.toBlend = .indeterminate :=
  separation_coupled_indeterminate
theorem sep_row13 :
    (List.range 22).filter (fun i => !decide ((buildCoupledRobustLP L ings).b i ≤
      mulVec (buildCoupledRobustLP L ings).A 6 (Vec.ofList slabCert.primal) i)) = [13] :=
  separation_coupled_failed_rows
theorem sep_cost : slabCert.primalObj = 230823137157/64675000000 := slabA_optimum

/-! ## 4. Case C rescue and Case C5 -/

theorem rescue_verified :
    evaluateFrozenSlabBenchmark (slabBlendOf widened5 (Vec.ofList rescueCert.primal)) = .verified :=
  caseC_rescue_verified
theorem rescue_cost : rescueCert.primalObj = 15195533967/3184000000 := caseC_rescue_optimum
theorem c5_infeasible :
    evaluateSlabWithFarkas L widenedC5 rescueCert.primal caseC5Ray = .infeasible := caseC5_verdict

/-! ## 5. Length-mismatch guards (with the valid Case C5 ray) -/

theorem farkas_len7 :
    evaluateSlabWithFarkas L widenedC5 [0, 0, 0, 0, 0, 0, 1] caseC5Ray = .invalid := by
  decide +kernel
theorem farkas_len5 :
    evaluateSlabWithFarkas L widenedC5 [1/5, 1/5, 1/5, 1/5, 1/5] caseC5Ray = .invalid := by
  decide +kernel
theorem plant_len7 :
    evaluatePlantBatch L ings5 defaultScale (batch1 ++ [0]) = .invalid := by decide +kernel
theorem plant_len5 :
    evaluatePlantBatch L ings5 defaultScale batch1.dropLast = .invalid := by decide +kernel

/-! ## 6. Margins and plant-scale certification -/

/-- The un-guardbanded 5a optimum is not certified under the tightened limits (DECISIONS: the
    frozen wrapper takes no limits, so this uses `evaluateSlab` with `tightenLimits`). -/
theorem slabA_fails_guardband :
    evaluateSlab (tightenLimits L defaultMargins) slabBlend = .indeterminate := by
  decide +kernel
theorem slabA_guardband_failed_rows :
    (List.range 22).filter (fun i => !decide ((buildSlabRobustLP Lg ings5).b i ≤
      mulVec (buildSlabRobustLP Lg ings5).A 6 (Vec.ofList slabCert.primal) i)) = [6, 8, 15, 17] := by
  decide +kernel

/-- The 5a optimum scaled to a 100 kg batch (unrounded) fails the ±50 g / ±10 g weighing check. -/
def slabMasses : List Rat := slabCert.primal.map (· * 100)

theorem slabA_fails_scale :
    evaluatePlantBatch L ings5 defaultScale slabMasses = .indeterminate := by decide +kernel

theorem sheet1_verified : evaluatePlantBatch L ings5 defaultScale batch1 = .verified :=
  batch1_verified
theorem sheet2_verified : evaluatePlantBatch Lg ings5 defaultScale batch2 = .verified :=
  batch2_verified
theorem sheet1_cost_value :
    vsum 6 (fun j => sRowOf (fun s => s.ing.costPerKg) ings5 j * Vec.ofList batch1 j) /
      vsum 6 (Vec.ofList batch1) = 359947/100000 := batch1_cost
theorem sheet2_cost_value :
    vsum 6 (fun j => sRowOf (fun s => s.ing.costPerKg) ings5 j * Vec.ofList batch2 j) /
      vsum 6 (Vec.ofList batch2) = 372977/100000 := batch2_cost

/-- An adversarial +60 g beef weighing on sheet 1 (tolerance ±50 g) leaves the weighing box,
    so `batch1_sound` makes no claim about it. -/
def adversarialBeef : List Rat := [4096/100, 326/10, 217/10, 17/10, 16/10, 15/10]

theorem adversarial_exits_massbox :
    ¬ (Vec.ofList adversarialBeef 0 ≤
        Vec.ofList batch1 0 + defaultScale.batchMassKg * Vec.ofList defaultScale.taus 0) := by
  decide +kernel

/-! ## 7. Plant input validation (Gemini Phase 5 audit)

Each malformed weighing spec or batch sheet is `.invalid`, not vacuously `.verified`. -/

/-- Case D meatless slurry (sums to 100 kg). -/
def meatlessSlurry : List Rat := [0, 0, 768/10, 20, 17/10, 15/10]

def negTauScale : ScaleSpec := { defaultScale with taus := List.replicate 6 (-5/10000) }
def negMassScale : ScaleSpec := { defaultScale with batchMassKg := -100 }
def noTauScale : ScaleSpec := { defaultScale with taus := [] }
def negBandScale : ScaleSpec := { defaultScale with seasoningBand := -1 }

theorem plant_rejects_negative_taus :
    evaluatePlantBatch L ings5 negTauScale meatlessSlurry = .invalid := by decide +kernel
theorem plant_rejects_negative_batch_mass :
    evaluatePlantBatch L ings5 negMassScale slabMasses = .invalid := by decide +kernel
theorem plant_rejects_negative_masses :
    evaluatePlantBatch L ings5 defaultScale (batch1.map (-·)) = .invalid := by decide +kernel
theorem plant_rejects_wrong_tau_length :
    evaluatePlantBatch L ings5 noTauScale batch1 = .invalid := by decide +kernel
theorem plant_rejects_negative_band :
    evaluatePlantBatch L ings5 negBandScale batch1 = .invalid := by decide +kernel
/-- Sheet masses ×10 sum to 1000 kg against a declared 100 kg batch. -/
theorem plant_rejects_mass_sum_mismatch :
    evaluatePlantBatch L ings5 defaultScale (batch1.map (· * 10)) = .invalid := by decide +kernel
theorem batch1_inputs_valid : checkPlantInputsValid L ings5 defaultScale batch1 = true := by
  decide +kernel
theorem batch1_nonempty :
    ∀ j < ings5.length, 0 ≤ Vec.ofList batch1 j ∧
      Vec.ofList batch1 j - defaultScale.batchMassKg * Vec.ofList defaultScale.taus j ≤
        Vec.ofList batch1 j ∧
      Vec.ofList batch1 j ≤
        Vec.ofList batch1 j + defaultScale.batchMassKg * Vec.ofList defaultScale.taus j :=
  checkPlantBatch_nonempty (evaluatePlantBatch_verified_sound batch1_verified)

end RobustFormulation.Phase5Regressions
