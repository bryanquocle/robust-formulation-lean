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

/-! # Phase 5 Gate 3 remediation regressions (audits/phase-5/Phase5-Claude-Remediation.md §B3) -/

namespace RobustFormulation.Phase5Gate3
open RobustFormulation RobustFormulation.Witnesses RobustFormulation.Phase4Witnesses
open RobustFormulation.Phase5Witnesses RobustFormulation.Phase5Regressions

set_option maxHeartbeats 16000000

/-! ## P5-01: the risky sheet and duplicate clash -/

/-- Beef −100 g, pork +100 g versus sheet 1. -/
def risky : List Rat := [408/10, 327/10, 217/10, 17/10, 8/5, 3/2]

theorem p501_risky_indeterminate :
    evaluatePlantBatch L ings5 defaultScale risky = .indeterminate := by decide +kernel

/-- An in-tolerance weighing of `risky` and an admissible slab lot. -/
def weighed : List Rat := [4075/100, 3275/100, 2165/100, 169/100, 159/100, 149/100]
def within (b m : List Rat) (s : ScaleSpec) : Bool :=
  allLt b.length (fun i => decide (qabs (Vec.ofList m i - Vec.ofList b i) ≤
    s.batchMassKg * Vec.ofList s.taus i))
def lot : List Comp :=
  [⟨22/100, 61/100, 16/100, 0⟩, ⟨53/100, 37/100, 9/100, 0⟩, ⟨0, 1, 0, 0⟩,
   ⟨15/1000, 6/100, 88/100, 1/100⟩, ⟨0, 0, 0, 1⟩, ⟨3/100, 8/100, 6/100, 1/10⟩]
def total (k : IngredientBox → LinCoeff) (b : List Rat) : Rat :=
  realSum k (batchBlend ings5 b).toBlend lot

theorem p501_weighed_exceeds_fat :
    within risky weighed defaultScale = true ∧ checkNominalSlabInBox ings5 lot = true ∧
    total fatK weighed / L.cookYield.lo = 527851/1758592 ∧
    total fatK weighed / L.cookYield.lo > L.maxFat := by decide +kernel

def beef : SlabIngredientBox := ings5[0]'(by decide)
def clash : List SlabIngredientBox := ings5 ++ [{ beef with residual := ⟨9/1000, 12/1000⟩ }]
def seven : ScaleSpec := { defaultScale with taus := defaultScale.taus ++ [0] }

theorem p501_duplicate_clash_invalid :
    evaluatePlantBatch L clash seven (batch1 ++ [0]) = .invalid := by decide +kernel

/-! ## P5-02: designated scale and 0.1 kg grid -/

theorem p502_sheet1_designated :
    evaluateDesignatedPlantSheet L ings5 defaultScale batch1 = .verified := by decide +kernel
theorem p502_sheet2_designated :
    evaluateDesignatedPlantSheet Lg ings5 defaultScale batch2 = .verified := by decide +kernel

def ten : ScaleSpec := { defaultScale with batchMassKg := 10 }
def device : ScaleSpec := { ten with taus := ten.taus.map (fun t => t * 10) }
def small : List Rat := batch1.map (fun m => m / 10)

/-- Fractional tolerances survive resizing to 10 kg; the designated contract does not. -/
theorem p502_small_generic_verified : evaluatePlantBatch L ings5 ten small = .verified := by
  decide +kernel
theorem p502_small_designated_invalid :
    evaluateDesignatedPlantSheet L ings5 ten small = .invalid := by decide +kernel
/-- Keeping the absolute 50 g / 10 g device errors at 10 kg is not certified. -/
theorem p502_device_indeterminate : evaluatePlantBatch L ings5 device small = .indeterminate := by
  decide +kernel

def swapped : ScaleSpec :=
  { defaultScale with taus := [1/10000, 1/10000, 1/10000, 5/10000, 5/10000, 5/10000] }
theorem p502_swapped_taus_invalid :
    evaluateDesignatedPlantSheet L ings5 swapped batch1 = .invalid := by decide +kernel

def fine : List Rat := [40901/1000, 32599/1000, 217/10, 17/10, 8/5, 3/2]
theorem p502_fine_generic_verified : evaluatePlantBatch L ings5 defaultScale fine = .verified := by
  decide +kernel
theorem p502_fine_designated_invalid :
    evaluateDesignatedPlantSheet L ings5 defaultScale fine = .invalid := by decide +kernel

/-! ## P5-03: weighing domain -/

def aboveTau (x : List Rat) : Bool :=
  allLt 6 (fun j => decide (Vec.ofList defaultScale.taus j ≤ Vec.ofList x j))

/-- Every certified target and sheet sits in the exact domain `x j ≥ τ j`. -/
theorem p503_exact_domain :
    aboveTau scaleCert.primal = true ∧ aboveTau guardCert.primal = true ∧
    aboveTau (batch1.map (· / 100)) = true ∧ aboveTau (batch2.map (· / 100)) = true := by
  decide +kernel

/-- A zero-use split line with `τ = 0` costs nothing: still `.verified`. -/
theorem p503_zero_use_zero_tau :
    evaluatePlantBatch L (ings5 ++ [beef]) seven (batch1 ++ [0]) = .verified := by decide +kernel

def split : List SlabIngredientBox := ings5 ++ [beef]
def zeroLine : ScaleSpec := { defaultScale with taus := [0, 0, 0, 0, 0, 0, 6/1000] }
def halfLine : ScaleSpec := { defaultScale with taus := [0, 0, 0, 0, 0, 0, 3/1000] }

/-- Conservatism witness: `[−0.6, 0.6]` kg on a zero-use line fails, though the physical box
    `[0, 0.6]` passes row checks when recentred as `0.3 ± 0.3`. -/
theorem p503_conservatism :
    evaluatePlantBatch L split zeroLine (batch1 ++ [0]) = .indeterminate ∧
    checkPlantRows L split halfLine (batch1 ++ [3/10]) = true := by decide +kernel

/-! ## P5-05: residual sensitivity and C5 attainment -/

def wider : SlabIngredientBox := widened5[0]'(by decide)
def extra : SlabIngredientBox := { wider with residual := ⟨8/1000, 13/1000⟩ }

/-- Raising beef `r.hi` from 0.012 to 0.013 breaks the fixed rescue blend. -/
theorem p505_rescue_sensitive :
    evaluateSlab L (slabBlendOf (extra :: widened5.tail) (Vec.ofList rescueCert.primal))
      = .indeterminate := by decide +kernel

def c5lot : List Comp :=
  [⟨22/100, 692/1000, 8/100, 0⟩, ⟨53/100, 412/1000, 5/100, 0⟩, ⟨0, 1, 0, 0⟩,
   ⟨15/1000, 6/100, 89/100, 1/100⟩, ⟨0, 0, 0, 1⟩, ⟨3/100, 8/100, 8/100, 1/10⟩]
theorem p505_c5_branch2_attained :
    checkNominalSlabInBox widenedC5 c5lot = true ∧
    (widenedC5.zip c5lot).all (fun p =>
      decide ((branch2K p.1.ing).eval p.2 = (branch2K p.1.ing).slabUpper p.1)) = true := by
  decide +kernel

def saltyLot : List Comp :=
  [⟨22/100, 692/1000, 8/100, 0⟩, ⟨53/100, 412/1000, 5/100, 0⟩, ⟨0, 1, 0, 0⟩,
   ⟨15/1000, 6/100, 88/100, 15/1000⟩, ⟨0, 0, 0, 1⟩, ⟨3/100, 8/100, 6/100, 12/100⟩]
theorem p505_c5_salt_attained :
    checkNominalSlabInBox widenedC5 saltyLot = true ∧
    (widenedC5.zip saltyLot).all (fun p =>
      decide ((saltK p.1.ing).eval p.2 = (saltK p.1.ing).slabUpper p.1)) = true := by
  decide +kernel

/-! ## P5-06: solids cook-loss sensitivity (moisture-only shrink is an assumption) -/

def yHi : Rat := L.cookYield.hi
def combo (fatLoss protLoss : Rat) : Rat :=
  (total fatK batch1 - fatLoss) / yHi +
  addedWater318 (total moistureK batch1 + fatLoss + protLoss)
    (total proteinK batch1 - protLoss) (total group2ProteinK batch1) yHi L.group2Allowance

/-- 30 g / 100 kg of fat lost instead of water at `Y = 0.92` leaves fat + added water fixed. -/
theorem p506_fat_swap_neutral : combo (3/10000) 0 = combo 0 0 := by decide +kernel
/-- The same swap on Group 1 protein drops protein below `L.minProtein` and raises fat + added
    water by `5 · (3/10000) / 0.92`. -/
theorem p506_protein_swap :
    total proteinK batch1 / yHi ≥ L.minProtein ∧
    (total proteinK batch1 - 3/10000) / yHi < L.minProtein ∧
    combo 0 (3/10000) = combo 0 0 + 5 * (3/10000) / (23/25) := by decide +kernel

/-! ## P5-07: checked guardband entry point -/

theorem p507_guardbanded_sheet2 :
    evaluateGuardbandedPlantBatch L defaultMargins ings5 defaultScale batch2 = .verified := by
  decide +kernel

def relax : MarginSpec := ⟨-1/1000, 0, -1/1000, 0, 0, 0, 0⟩
def inverted : MarginSpec := { defaultMargins with saltLoMargin := 1/100 }
def below : MarginSpec := { defaultMargins with fatMargin := 31/100 }

theorem p507_relax_invalid :
    evaluateGuardbandedPlantBatch L relax ings5 defaultScale risky = .invalid := by decide +kernel
theorem p507_inverted_invalid :
    evaluateGuardbandedPlantBatch L inverted ings5 defaultScale batch2 = .invalid := by
  decide +kernel
theorem p507_below_invalid :
    evaluateGuardbandedPlantBatch L below ings5 defaultScale batch2 = .invalid := by
  decide +kernel

/-- The guardbanded verdict lifts back to the baseline `L`. -/
theorem p507_sheet2_baseline_sound :
    ∀ μ : Vec, (∀ j < ings5.length, 0 ≤ μ j ∧
        Vec.ofList batch2 j - defaultScale.batchMassKg * Vec.ofList defaultScale.taus j ≤ μ j ∧
        μ j ≤ Vec.ofList batch2 j + defaultScale.batchMassKg * Vec.ofList defaultScale.taus j) →
      SlabBandCompliant L defaultScale.seasoningBand
        (slabBlendOf ings5 (fun j => μ j / vsum ings5.length μ)) :=
  evaluateGuardbandedPlantBatch_verified_sound p507_guardbanded_sheet2

end RobustFormulation.Phase5Gate3
