-- Phase 7 permanent regressions (audits/phase-7/Phase7-Spec-and-Handoff.md §4).
-- Every numeric claim is kernel-checked (`decide +kernel`), kernel reduction only.
--
-- Architecture check: `RobustFormulation/CpgLabeling.lean` imports only
-- `RobustFormulation.SlabCore` and `RobustFormulation.Checker`, and never names a sausage or
-- dairy type. `lake build RobustFormulation.CpgLabeling` builds 13 jobs (SlabCore, Types,
-- BoxRobust, Certificates, Checker and their toolchain deps); no Phase 1–6 module is compiled.
-- The Python suite (`Phase7Pipeline.test_cpg_module_imports`) enforces the import list textually.
import RobustFormulation.Phase7Witnesses

namespace RobustFormulation.Phase7Regressions
open RobustFormulation RobustFormulation.Phase7Witnesses

set_option maxHeartbeats 16000000

/-! ## Slab versus independent box, tight calories -/

theorem sep_slab_verified : evaluateFrozenCpgBenchmark slabBlend = .verified :=
  separation_slab_verified
theorem sep_box_indeterminate : evaluateCpgBox Lcpg slabBlend = .indeterminate :=
  separation_box_indeterminate
theorem sep_box_row9 :
    (List.range 20).filter (fun i => !decide ((buildCpgBoxLP Lcpg bars7).b i ≤
      mulVec (buildCpgBoxLP Lcpg bars7).A 7 (Vec.ofList slabCert.primal) i)) = [9] :=
  separation_box_failed_rows
theorem sep_tight_box_infeasible :
    ∀ x : Vec, ¬ CpgBoxEndpoints LtightCal (cpgBlendOf bars7 x) := tightCal_no_box_blend
theorem sep_tight_slab_verified :
    evaluateCpg LtightCal (cpgBlendOf bars7 (Vec.ofList tightCert.primal)) = .verified :=
  tightCal_slab_verified

/-! ## 21 CFR 101.9(c) rounding grid -/

def withLabel (f : CpgLabel → CpgLabel) : CpgLimits := { Lcpg with label := f Lcpg.label }
def cal (v : Rat) : CpgLimits := withLabel fun l => { l with declCalories := v }

theorem grid_cal25_valid : checkCpgLimitsValid (cal 25) = true := by decide +kernel
theorem grid_cal25_label_valid : checkCpgLabelValid (cal 25).label = true := by decide +kernel
theorem grid_cal27_invalid : evaluateCpg (cal 27) slabBlend = .invalid := by decide +kernel
theorem grid_cal125_invalid : evaluateCpg (cal 125) slabBlend = .invalid := by decide +kernel
theorem grid_cal123_invalid : evaluateCpg (cal 123) slabBlend = .invalid := by decide +kernel
theorem grid_fat23_invalid :
    evaluateCpg (withLabel fun l => { l with declTotalFat := 23/10 }) slabBlend = .invalid := by
  decide +kernel
theorem grid_sfat_over_fat_invalid :
    evaluateCpg (withLabel fun l => { l with declSatFat := 3 }) slabBlend = .invalid := by
  decide +kernel
theorem grid_na117_invalid :
    evaluateCpg (withLabel fun l => { l with declSodiumMg := 117 }) slabBlend = .invalid := by
  decide +kernel
theorem grid_na145_invalid :
    evaluateCpg (withLabel fun l => { l with declSodiumMg := 145 }) slabBlend = .invalid := by
  decide +kernel
theorem grid_fiber_fraction_invalid :
    evaluateCpg (withLabel fun l => { l with declFiber := 28/5 }) slabBlend = .invalid := by
  decide +kernel
theorem grid_default_valid : checkCpgLabelValid defaultCpgLabel = true := by decide +kernel

/-! ## Physical guards: sodium inside the ash, non-empty slab -/

def oats : CpgIngredient := bars7[0]'(by decide)
def chicory : CpgIngredient := bars7[1]'(by decide)
def salt : CpgIngredient := bars7[6]'(by decide)
def withSlot (i : Nat) (s : CpgIngredient) : List CpgIngredient := bars7.set i s
def slabX : Vec := Vec.ofList slabCert.primal

/-- Sodium up to 99.5% of the salt with only 99.2% ash: `sodium.hi > residual.lo`. -/
def saltOver : CpgIngredient := { salt with sodium := ⟨385/1000, 995/1000⟩ }
/-- Residual 50–60%: `∑ lo > 1 - residual.lo`, no lot closes. -/
def oatsHeavy : CpgIngredient := { oats with residual := ⟨1/2, 3/5⟩ }
/-- Residual 0–0.1%, carbohydrate 40–47%: `∑ hi = 0.993 < 1 - residual.hi = 0.999`. -/
def oatsShort : CpgIngredient :=
  { oats with residual := ⟨0, 1/1000⟩, availCarb := ⟨2/5, 47/100⟩ }

theorem sodium_over_ash_line_invalid : checkCpgIngredientValid saltOver = false := by
  decide +kernel
theorem sodium_over_ash_invalid :
    evaluateFrozenCpgBenchmark (cpgBlendOf (withSlot 6 saltOver) slabX) = .invalid := by
  decide +kernel
theorem empty_slab_heavy_rejected : checkSlabBoxValid oatsHeavy.toSlabBox = false := by
  decide +kernel
theorem empty_slab_short_rejected : checkSlabBoxValid oatsShort.toSlabBox = false := by
  decide +kernel
theorem empty_slab_heavy_invalid :
    evaluateFrozenCpgBenchmark (cpgBlendOf (withSlot 0 oatsHeavy) slabX) = .invalid := by
  decide +kernel
theorem empty_slab_short_invalid :
    evaluateFrozenCpgBenchmark (cpgBlendOf (withSlot 0 oatsShort) slabX) = .invalid := by
  decide +kernel

/-! ## Trimmed duplicate names -/

def oatsPad : CpgIngredient := { oats with name := "rolled_oats " }
def oatsPadCheap : CpgIngredient := { oatsPad with costPerKg := 1/10 }
def sheet8 : List Rat := cpgBatchSheet ++ [0]
def scale8 : CpgScaleSpec := { defaultCpgScale with taus := defaultCpgScale.taus ++ [1/1000] }

theorem trim_clash_inconsistent :
    checkCpgDuplicatesConsistent [(oats, 1/2), (oatsPadCheap, 1/2)] = false := by decide +kernel
theorem trim_clash_invalid : evaluateCpg Lcpg [(oats, 1/2), (oatsPadCheap, 1/2)] = .invalid := by
  decide +kernel
theorem trim_clash_batch_invalid :
    evaluateCpgBatch Lcpg (bars7 ++ [oatsPadCheap]) scale8 sheet8 = .invalid := by decide +kernel
theorem trim_alias_consistent :
    checkCpgDuplicatesConsistent [(oats, 1/2), (oatsPad, 1/2)] = true := by decide +kernel
/-- Generic Tier 1 permits a consistent alias (same lot under a padded name). -/
theorem trim_alias_generic_permitted :
    evaluateCpgBatch Lcpg (bars7 ++ [oatsPad]) scale8 sheet8 ≠ .invalid := by decide +kernel
theorem trim_alias_names_not_distinct :
    checkCpgNamesTrimmedDistinct (bars7 ++ [oatsPad]) = false := by decide +kernel
/-- Designated Tier 2 rejects the alias even in canonical slot order (salt slot renamed). -/
theorem trim_alias_designated_invalid :
    evaluateDesignatedCpgBatch Lcpg (withSlot 6 { salt with name := "rolled_oats " })
      defaultCpgScale cpgBatchSheet = .invalid := by decide +kernel
theorem trim_alias_frozen_invalid : evaluateFrozenCpgBatchSheet sheet8 = .invalid := by
  decide +kernel
theorem bars7_names_distinct : checkCpgNamesTrimmedDistinct bars7 = true := by decide +kernel
theorem bars7_canonical : isCanonicalCpgRoles bars7 = true := by decide +kernel
theorem designated_limits_default : isDesignatedCpgLimits Lcpg = true := by decide +kernel
theorem blank_name_invalid : checkCpgIngredientValid { oats with name := " \t " } = false := by
  decide +kernel

/-! ## Length guards (with the valid Case C ray) -/

theorem farkas_len8 :
    evaluateCpgWithFarkas LcaseC bars7 [1, 0, 0, 0, 0, 0, 0, 0] caseCRay = .invalid := by
  decide +kernel
theorem farkas_len6 :
    evaluateCpgWithFarkas LcaseC bars7 [1, 0, 0, 0, 0, 0] caseCRay = .invalid := by
  decide +kernel
theorem farkas_len7_infeasible :
    evaluateCpgWithFarkas LcaseC bars7 [1, 0, 0, 0, 0, 0, 0] caseCRay = .infeasible :=
  caseC_verdict
theorem batch_len8 : evaluateCpgBatch Lcpg bars7 defaultCpgScale sheet8 = .invalid := by
  decide +kernel
theorem batch_len6 :
    evaluateCpgBatch Lcpg bars7 defaultCpgScale [2903/10, 173/10, 393/10, 289/10, 53/5, 1136/10]
      = .invalid := by decide +kernel

/-! ## Designated (Tier 2) and frozen (Tier 3) rejections -/

def designated (ss : List CpgIngredient) (m : List Rat) : Verdict :=
  evaluateDesignatedCpgBatch Lcpg ss defaultCpgScale m
def permuted : List CpgIngredient := chicory :: oats :: bars7.drop 2
def permutedSheet : List Rat := 173/10 :: 2903/10 :: cpgBatchSheet.drop 2
def relaxed : CpgLimits := { Lcpg with minGrainBase := 39/100 }
def swapped : CpgScaleSpec := { defaultCpgScale with taus := defaultCpgScale.taus.reverse }
def negTau : CpgScaleSpec := { defaultCpgScale with taus := defaultCpgScale.taus.map (-·) }
def negBatch : CpgScaleSpec := { defaultCpgScale with batchMassKg := -500 }
def offGrid : List Rat := [29035/100, 1725/100, 393/10, 289/10, 53/5, 111, 13/5]
def negMass : List Rat := [293, 173/10, 393/10, 289/10, 53/5, 111, -1/10]

theorem permuted_designated_invalid : designated permuted permutedSheet = .invalid := by
  decide +kernel
theorem relaxed_designated_invalid :
    evaluateDesignatedCpgBatch relaxed bars7 defaultCpgScale cpgBatchSheet = .invalid := by
  decide +kernel
theorem relaxed_generic_verified :
    evaluateCpgBatch relaxed bars7 defaultCpgScale cpgBatchSheet = .verified := by decide +kernel
theorem swapped_designated_invalid :
    evaluateDesignatedCpgBatch Lcpg bars7 swapped cpgBatchSheet = .invalid := by decide +kernel
theorem wrong_length_designated_invalid : designated bars7 sheet8 = .invalid := by decide +kernel
theorem offgrid_sum : vsum 7 (Vec.ofList offGrid) = 500 := by decide +kernel
theorem offgrid_designated_invalid : designated bars7 offGrid = .invalid := by decide +kernel
theorem offgrid_frozen_invalid : evaluateFrozenCpgBatchSheet offGrid = .invalid := by
  decide +kernel
theorem neg_taus_invalid :
    evaluateDesignatedCpgBatch Lcpg bars7 negTau cpgBatchSheet = .invalid := by decide +kernel
theorem neg_taus_generic_invalid :
    evaluateCpgBatch Lcpg bars7 negTau cpgBatchSheet = .invalid := by decide +kernel
theorem neg_batch_invalid :
    evaluateDesignatedCpgBatch Lcpg bars7 negBatch cpgBatchSheet = .invalid := by decide +kernel
theorem neg_batch_generic_invalid :
    evaluateCpgBatch Lcpg bars7 negBatch cpgBatchSheet = .invalid := by decide +kernel
theorem neg_mass_sum : vsum 7 (Vec.ofList negMass) = 500 := by decide +kernel
theorem neg_mass_designated_invalid : designated bars7 negMass = .invalid := by decide +kernel
theorem neg_mass_frozen_invalid : evaluateFrozenCpgBatchSheet negMass = .invalid := by
  decide +kernel
theorem designated_batch_verified : designated bars7 cpgBatchSheet = .verified := batch_verified
theorem frozen_batch_positive : evaluateFrozenCpgBatchSheet cpgBatchSheet = .verified :=
  frozen_cpg_batch_verified

/-! ## Exact domain, disclosure, protein margin -/

theorem exact_domain_continuous :
    allLt 7 (fun j => decide (Vec.ofList defaultCpgScale.taus j ≤ Vec.ofList scaleCert.primal j))
      = true := scale_exact_domain
theorem exact_domain_batch :
    allLt 7 (fun j => decide (defaultCpgScale.batchMassKg * Vec.ofList defaultCpgScale.taus j ≤
      Vec.ofList cpgBatchSheet j)) = true := batch_exact_domain
theorem disclosure_clear {lim : CpgLimits} {b : CpgBlend} {r : List CpgComp} {na : List Rat}
    (hl : lim = defaultCpgLimits) (h : CpgCompliant lim b r na) :
    40 * gRealSum cpgTotalFatK b r ≤ 13 ∧ 40 * gRealSum cpgSatFatK b r ≤ 4 ∧
      40 * 1000 * gNaSum b na ≤ 480 := by
  subst hl; exact cpgCompliant_disclosure_clear h
theorem protein_margin : (800172/250025 : Rat) - 16/5 = 92/250025 := batch_protein_margin

/-! ## Cases B1, B2, C, D -/

theorem caseB1_fiber_is_threshold :
    40 * gLinSum (fun s => cpgFiberK.gSlabLower s)
      (cpgBlendOf (nominalCpgIngredients bars7 nomsCpg) (Vec.ofList caseB1Cert.primal)) = 28/5 :=
  caseB1_fiber
theorem caseB1_trap :
    evaluateFrozenCpgBenchmark
      (cpgBlendOf (nominalCpgIngredients bars7 nomsCpg) (Vec.ofList caseB1Cert.primal)) =
      .indeterminate := caseB1_classI_fails
theorem caseB2_fails :
    ¬ CpgCompliant Lcpg (cpgBlendOf bars7 (Vec.ofList nominalCert.primal))
      (caseB2Lots.map (·.comp)) (caseB2Lots.map (·.sodium)) := caseB2_not_compliant
theorem caseC_infeasible : ∀ x : Vec, ¬ CpgSlabEndpoints LcaseC (cpgBlendOf bars7 x) :=
  caseC_no_blend
theorem caseD1_rows :
    (List.range 20).filter (fun i => !decide ((buildCpgSlabLP Lcpg bars7).b i ≤
      mulVec (buildCpgSlabLP Lcpg bars7).A 7 (Vec.ofList caseD1) i)) = [8, 10, 11, 16, 17] :=
  caseD1_failed_rows
theorem caseD2_rows :
    (List.range 20).filter (fun i => !decide ((buildCpgSlabLP Lcpg bars7).b i ≤
      mulVec (buildCpgSlabLP Lcpg bars7).A 7 (Vec.ofList caseD2) i)) = [10, 11] :=
  caseD2_failed_rows

end RobustFormulation.Phase7Regressions
