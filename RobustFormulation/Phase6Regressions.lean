-- Phase 6 permanent regressions (audits/phase-6/Phase6-Spec-and-Handoff.md §4).
-- Every numeric claim is kernel-checked (`decide +kernel`), kernel reduction only.
--
-- Architecture check: `RobustFormulation/DairyStandardization.lean` imports only
-- `RobustFormulation.SlabCore` and `RobustFormulation.Checker`, and never names a sausage type.
-- `lake build RobustFormulation.DairyStandardization` builds 13 jobs (SlabCore, Types, BoxRobust,
-- Certificates, Checker and their toolchain deps); no Phase 1–5 module is compiled. The Python
-- suite (`Phase6Pipeline.test_dairy_module_imports`) enforces the import list textually.
import RobustFormulation.Phase6Witnesses

namespace RobustFormulation.Phase6Regressions
open RobustFormulation RobustFormulation.Phase6Witnesses

set_option maxHeartbeats 16000000

/-! ## Slab versus independent box -/

theorem sep_slab_verified : evaluateFrozenDairyBenchmark slabBlend = .verified :=
  separation_slab_verified
theorem sep_box_indeterminate : evaluateDairyBox Ldairy slabBlend = .indeterminate :=
  separation_box_indeterminate
theorem sep_box_row8 :
    (List.range 10).filter (fun i => !decide ((buildDairyBoxLP Ldairy streams5).b i ≤
      mulVec (buildDairyBoxLP Ldairy streams5).A 5 (Vec.ofList slabCert.primal) i)) = [8] :=
  separation_box_failed_rows
theorem sep_tight_box_infeasible :
    ∀ x : Vec, ¬ DairyBoxEndpoints LtightTS (dairyBlendOf streams5 x) := tightTS_no_box_blend
theorem sep_tight_slab_verified : evaluateDairy LtightTS slabBlend = .verified :=
  tightTS_slab_verified

/-! ## Empty equality slab -/

/-- `∑ hi = 0.0395 + 0.0890 + 0.8700 = 0.9985 < 1`: no lot can close. -/
def shortStream : DairyStream :=
  ⟨"raw_milk", .rawMilk, ⟨345/10000, 395/10000⟩, ⟨840/10000, 890/10000⟩, ⟨8600/10000, 8700/10000⟩,
   48/100⟩
/-- `∑ lo = 0.0345 + 0.0840 + 0.8900 = 1.0085 > 1`. -/
def heavyStream : DairyStream :=
  ⟨"raw_milk", .rawMilk, ⟨345/10000, 395/10000⟩, ⟨840/10000, 890/10000⟩, ⟨8900/10000, 9000/10000⟩,
   48/100⟩

theorem empty_slab_short_rejected : checkSlabBoxValid shortStream.toSlabBox = false := by
  decide +kernel
theorem empty_slab_heavy_rejected : checkSlabBoxValid heavyStream.toSlabBox = false := by
  decide +kernel
theorem empty_slab_short_invalid :
    evaluateFrozenDairyBenchmark (dairyBlendOf (shortStream :: streams5.tail)
      (Vec.ofList slabCert.primal)) = .invalid := by decide +kernel
theorem empty_slab_heavy_invalid :
    evaluateFrozenDairyBenchmark (dairyBlendOf (heavyStream :: streams5.tail)
      (Vec.ofList slabCert.primal)) = .invalid := by decide +kernel

/-! ## Duplicate stream with conflicting metadata -/

def rawMilk : DairyStream := streams5[0]'(by decide)
def clash : List DairyStream := streams5 ++ [{ rawMilk with costPerKg := 1/10 }]
def split : List DairyStream := streams5 ++ [rawMilk]

theorem duplicate_clash_invalid :
    evaluateFrozenDairyBenchmark (dairyBlendOf clash (Vec.ofList (slabCert.primal ++ [0])))
      = .invalid := by decide +kernel
/-- A consistent split lot is allowed. -/
theorem duplicate_split_verified :
    evaluateFrozenDairyBenchmark (dairyBlendOf split (Vec.ofList (slabCert.primal ++ [0])))
      = .verified := by decide +kernel

/-! ## Length guards (with the valid Case C ray) -/

theorem farkas_len7 :
    evaluateDairyWithFarkas Ldairy streams5 [1, 0, 0, 0, 0, 0, 0] caseCRay = .invalid := by
  decide +kernel
theorem farkas_len4 :
    evaluateDairyWithFarkas Ldairy streams5 [1/4, 1/4, 1/4, 1/4] caseCRay = .invalid := by
  decide +kernel
theorem farkas_caseC_len4 :
    evaluateDairyWithFarkas LcaseC streams3 [1, 0, 0, 0] caseCRay = .invalid := by decide +kernel
theorem batch_len7 :
    evaluateDairyBatch Ldairy streams5 defaultDairyScale (siloSheet ++ [0, 0]) = .invalid := by
  decide +kernel
theorem batch_len4 :
    evaluateDairyBatch Ldairy streams5 defaultDairyScale siloSheet.dropLast = .invalid := by
  decide +kernel

/-! ## Malformed metering specs and sheets -/

def negTau : DairyScaleSpec := { defaultDairyScale with taus := defaultDairyScale.taus.map (-·) }
def negBatch : DairyScaleSpec := { defaultDairyScale with batchMassKg := -10000 }
def noTau : DairyScaleSpec := { defaultDairyScale with taus := [] }
def swapped : DairyScaleSpec :=
  { defaultDairyScale with taus := [2/10000, 2/10000, 1/1000, 1/1000, 0] }
def ton : DairyScaleSpec := { defaultDairyScale with batchMassKg := 1000 }
def tonDevice : DairyScaleSpec := { ton with taus := ton.taus.map (· * 10) }
def tonSheet : List Rat := siloSheet.map (· / 10)
def offGrid : List Rat := [187750/20, 1163/2, 5, 26, 0]

theorem reject_negative_taus :
    evaluateDairyBatch Ldairy streams5 negTau siloSheet = .invalid := by decide +kernel
theorem reject_negative_batch :
    evaluateDairyBatch Ldairy streams5 negBatch siloSheet = .invalid := by decide +kernel
theorem reject_negative_masses :
    evaluateDairyBatch Ldairy streams5 defaultDairyScale (siloSheet.map (-·)) = .invalid := by
  decide +kernel
theorem reject_wrong_tau_length :
    evaluateDairyBatch Ldairy streams5 noTau siloSheet = .invalid := by decide +kernel
theorem reject_designated_negative_taus :
    evaluateDesignatedDairyBatch Ldairy streams5 negTau siloSheet = .invalid := by decide +kernel
theorem reject_designated_wrong_tau_length :
    evaluateDesignatedDairyBatch Ldairy streams5 noTau siloSheet = .invalid := by decide +kernel

/-- `9387.5 / 581.5` kg sums to 10,000 kg but is off the 1 kg grid. -/
theorem offgrid_sum : vsum 5 (Vec.ofList offGrid) = 10000 := by decide +kernel
theorem offgrid_generic_indeterminate :
    evaluateDairyBatch Ldairy streams5 defaultDairyScale offGrid = .indeterminate := by
  decide +kernel
theorem offgrid_designated_invalid :
    evaluateDesignatedDairyBatch Ldairy streams5 defaultDairyScale offGrid = .invalid := by
  decide +kernel

/-- Scaling to a 1,000 kg batch keeps the fractional tolerances (generic `.verified`) but is not
    the designated silo contract. -/
theorem ton_generic_verified : evaluateDairyBatch Ldairy streams5 ton tonSheet = .verified := by
  decide +kernel
theorem ton_designated_invalid :
    evaluateDesignatedDairyBatch Ldairy streams5 ton tonSheet = .invalid := by decide +kernel
/-- Keeping the absolute ±10 kg / ±2 kg meter errors at 1,000 kg is not certified. -/
theorem ton_device_indeterminate :
    evaluateDairyBatch Ldairy streams5 tonDevice tonSheet = .indeterminate := by decide +kernel

theorem swapped_generic_indeterminate :
    evaluateDairyBatch Ldairy streams5 swapped siloSheet = .indeterminate := by decide +kernel
theorem swapped_designated_invalid :
    evaluateDesignatedDairyBatch Ldairy streams5 swapped siloSheet = .invalid := by decide +kernel

/-! ## Metering domain -/

theorem exact_domain_continuous :
    allLt 5 (fun j => decide (Vec.ofList defaultDairyScale.taus j ≤ Vec.ofList scaleCert.primal j))
      = true := scale_exact_domain
theorem exact_domain_silo :
    allLt 5 (fun j => decide (defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus j ≤
      Vec.ofList siloSheet j)) = true := silo_exact_domain
/-- The unused NFDM chute is closed: `τ = 0` and zero mass, so its interval is exactly `{0}`. -/
theorem unused_stream_zero_tau :
    Vec.ofList defaultDairyScale.taus 4 = 0 ∧ Vec.ofList siloSheet 4 = 0 ∧
      Vec.ofList scaleCert.primal 4 = 0 := by decide +kernel
theorem silo_nonempty :
    ∀ j < streams5.length, 0 ≤ Vec.ofList siloSheet j ∧
      Vec.ofList siloSheet j - defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus j ≤
        Vec.ofList siloSheet j ∧
      Vec.ofList siloSheet j ≤
        Vec.ofList siloSheet j + defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus j :=
  checkDairyBatch_nonempty (by
    have := evaluateDesignatedDairyBatch_verified_sound silo_verified
    simp only [checkDesignatedDairyBatch, Bool.and_eq_true] at this
    exact this.2)

/-! ## Cases B, C, D -/

theorem caseB_below_floor :
    dRealSum dairyFatK (dairyBlendOf streams5 (Vec.ofList nominalCert.primal)) caseBLot <
      Ldairy.minFat := by
  rw [caseB_fat]; decide +kernel
theorem caseB_fails :
    ¬ DairyCompliant Ldairy (dairyBlendOf streams5 (Vec.ofList nominalCert.primal)) caseBLot :=
  caseB_not_compliant
theorem caseC_infeasible :
    evaluateDairyWithFarkas LcaseC streams3 [1, 0, 0] caseCRay = .infeasible := caseC_verdict
theorem caseD_rows_2_3_4 :
    (List.range 10).filter (fun i => !decide ((buildDairySlabLP Ldairy streams6).b i ≤
      mulVec (buildDairySlabLP Ldairy streams6).A 6 (Vec.ofList caseD) i)) = [2, 3, 4] :=
  caseD_failed_rows

end RobustFormulation.Phase6Regressions

/-! # Phase 6 Gate 3 regressions (audits/phase-6/Phase6-Claude-Remediation.md, Track B2) -/

namespace RobustFormulation.Phase6Gate3
open RobustFormulation RobustFormulation.Phase6Witnesses

set_option maxHeartbeats 16000000

def raw := streams5[0]'(by decide)
def skim := streams5[1]'(by decide)
def cream := streams5[2]'(by decide)
def conc := streams5[3]'(by decide)
def powder := streams5[4]'(by decide)
def last (s : DairyStream) : List DairyStream := [raw, skim, cream, conc, s]
def designated (ss : List DairyStream) (m : List Rat) : Verdict :=
  evaluateDesignatedDairyBatch Ldairy ss defaultDairyScale m
/-- Actual metering `m` lies within the designated `± B τ j` box of sheet `b`. -/
def inside (b m : List Rat) : Bool :=
  b.length == 5 && m.length == 5 && allLt 5 (fun i =>
    decide (qabs (Vec.ofList m i - Vec.ofList b i) ≤
      defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus i))
/-- Realized milkfat of metering `m` on the Case B minimum-fat lots. -/
def fat (m : List Rat) : Rat := dRealSum dairyFatK (dairyBatchBlend streams5 m) caseBLot

/-! ## P6-01: designation binds limits, role order and distinct trimmed names -/

def permuted : List DairyStream := [raw, skim, powder, conc, cream]
theorem permuted_a_invalid : designated permuted [9280, 667, 0, 40, 13] = .invalid := by
  decide +kernel
theorem permuted_b_invalid : designated permuted [9206, 747, 10, 18, 19] = .invalid := by
  decide +kernel
/-- The canonical-order sheet with the same masses still fails (cream on a ±2 kg meter). -/
theorem canonical_order_indeterminate : designated streams5 [9280, 667, 13, 40, 0] = .indeterminate := by
  decide +kernel
def splitMass : List Rat := [9387, 482, 5, 26, 100]
theorem duplicate_skim_slot5_invalid : designated (last skim) splitMass = .invalid := by
  decide +kernel
theorem trailing_space_alias_invalid :
    designated (last { skim with name := "raw_milk " }) splitMass = .invalid := by decide +kernel
def relaxed : DairyLimits := { Ldairy with minFat := 32/1000, minTotalSolids := 119/1000 }
theorem relaxed_limits_invalid :
    evaluateDesignatedDairyBatch relaxed streams5 defaultDairyScale siloSheet = .invalid := by
  decide +kernel
/-- Tier 1 stays generic: custom limits are still checked, not refused. -/
theorem relaxed_generic_verified :
    evaluateDairyBatch relaxed streams5 defaultDairyScale siloSheet = .verified := by decide +kernel
theorem permuted_generic_verified :
    evaluateDairyBatch Ldairy permuted defaultDairyScale [9280, 667, 0, 40, 13] = .verified := by
  decide +kernel
theorem designated_silo_verified : designated streams5 siloSheet = .verified := silo_verified
theorem frozen_silo_positive : evaluateFrozenDairySiloSheet siloSheet = .verified :=
  frozen_silo_verified
theorem frozen_permuted_invalid : evaluateFrozenDairySiloSheet [9280, 667, 0, 40, 13] = .invalid := by
  decide +kernel
theorem streams5_names_distinct : checkDairyNamesTrimmedDistinct streams5 = true := by
  decide +kernel
theorem streams5_canonical : isCanonicalDairyRoles streams5 = true := by decide +kernel
theorem designated_limits_default : isDesignatedDairyLimits Ldairy = true := by decide +kernel

/-! ## P6-05a: the closed NFDM chute -/

def openChute : List Rat := [9387, 582, 5, 25, 1]
def oneKg : DairyScaleSpec := ⟨10000, [1/1000, 1/1000, 2/10000, 2/10000, 1/10000]⟩
theorem open_chute_designated_invalid : designated streams5 openChute = .invalid := by
  decide +kernel
theorem open_chute_frozen_invalid : evaluateFrozenDairySiloSheet openChute = .invalid := by
  decide +kernel
theorem open_chute_frozen_check : checkFrozenDairySiloSheet openChute = false := by decide +kernel
/-- Positive NFDM dosing goes through the generic tier with a positive `τ 4`: it fails here. -/
theorem open_chute_onekg_indeterminate :
    evaluateDairyBatch Ldairy streams5 oneKg openChute = .indeterminate := by decide +kernel
theorem nfdm_tau_zero : Vec.ofList defaultDairyScale.taus 4 = 0 := defaultDairyScale_nfdm_zero

/-! ## P6-02b: dry-powder moisture ceiling (21 CFR 131.125(a)) -/

def wetPowder : DairyStream := { addedWaterStream with role := .nfdm }
def powder6 : DairyStream := { powder with water := ⟨3/100, 6/100⟩ }
def diluted : List Rat := [9387, 562, 5, 36, 10]
theorem wetPowder_line_invalid : checkDairyLineValid (wetPowder, 1/1000) = false := by
  decide +kernel
theorem powder6_line_invalid : checkDairyLineValid (powder6, 1/1000) = false := by decide +kernel
theorem powder_plausible : checkDairyRolePlausible powder = true := by decide +kernel
theorem wetPowder_generic_invalid :
    evaluateDairyBatch Ldairy (last wetPowder) defaultDairyScale diluted = .invalid := by
  decide +kernel
theorem wetPowder_designated_invalid : designated (last wetPowder) diluted = .invalid := by
  decide +kernel
theorem powder6_frozen_benchmark_invalid :
    evaluateFrozenDairyBenchmark (dairyBlendOf (last powder6) (Vec.ofList slabCert.primal)) =
      .invalid := by decide +kernel
theorem added_water_line_valid : checkDairyLineValid (addedWaterStream, 0) = true := by
  decide +kernel
theorem caseD_still_rows_2_3_4 :
    (List.range 10).filter (fun i => !decide ((buildDairySlabLP Ldairy streams6).b i ≤
      mulVec (buildDairySlabLP Ldairy streams6).A 6 (Vec.ofList caseD) i)) = [2, 3, 4] :=
  caseD_failed_rows

/-! ## P6-05b: the 0.5 g milkfat margin and out-of-box sensitivity -/

def low : List Rat := [9377, 592, 3, 28, 0]
def beyond : List Rat := [9377, 592, 1499/500, 28, 0]
theorem low_inside : inside siloSheet low = true := by decide +kernel
theorem low_fat : fat low = 650001/20000000 := by decide +kernel
theorem low_margin_half_gram : (fat low - Ldairy.minFat) * 10000 = 1/2000 := by decide +kernel
theorem beyond_outside : inside siloSheet beyond = false := by decide +kernel
theorem beyond_fat : fat beyond = 8124993/249999950 := by decide +kernel
theorem beyond_below_floor : fat beyond < Ldairy.minFat := by decide +kernel

/-! ## P6-07: identifiers, trimming and escaped names -/

def asEmitted : DairyStream := { raw with name := "raw\x5fmilk" }
def asIntended : DairyStream := { raw with name := "raw\\x5fmilk" }
theorem escaped_distinct : asIntended.name ≠ raw.name ∧ asEmitted = raw := by decide +kernel
def rawPad : DairyStream := { raw with name := "raw_milk ", costPerKg := 1/10 }
theorem trim_clash_invalid : evaluateDairy Ldairy [(raw, 1/2), (rawPad, 1/2)] = .invalid := by
  decide +kernel
theorem trim_clash_role_invalid :
    evaluateDairy Ldairy [(raw, 1/2), ({ raw with name := " raw_milk", role := .cream }, 1/2)] =
      .invalid := by decide +kernel
theorem trim_split_consistent :
    checkDairyDuplicatesConsistent [(raw, 1/2), ({ raw with name := "raw_milk\t" }, 1/2)] = true := by
  decide +kernel
theorem escaped_name_distinct :
    checkDairyDuplicatesConsistent [(raw, 1/2), ({ asIntended with costPerKg := 1/10 }, 1/2)] =
      true := by decide +kernel
theorem blank_name_invalid : checkDairyLineValid ({ raw with name := " \t " }, 1) = false := by
  decide +kernel
theorem escaped_slot_designated_invalid : designated (last asEmitted) [9287, 582, 5, 26, 100] = .invalid := by
  decide +kernel

end RobustFormulation.Phase6Gate3
