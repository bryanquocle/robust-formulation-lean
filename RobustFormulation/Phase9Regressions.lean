/-
Phase 9 regressions (SPEC.md §13): adversarial cases for `AllergenGraph` on the frozen catalog
`Phase9Witnesses.skus7`. Every statement is kernel-checked.
-/
import RobustFormulation.Phase9Witnesses

namespace RobustFormulation.Phase9Regressions
open RobustFormulation.AllergenGraph RobustFormulation.Phase9Witnesses

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- A run on `Line_A` with the SKU's own direct allergens as its label. -/
def run (id pos : Nat) (s : AllergenSKU) (c : CleaningAction := .none)
    (parents : List Nat := []) (rank : Nat := 0) (line : String := "Line_A") : ProductionRun :=
  ⟨id, line, pos, s, skuDirect s, [], c, parents, rank⟩

/-! ## Rework graph validity -/

theorem self_loop_invalid :
    evaluateSchedule [run 0 0 sku1 .none [0] 0] = .invalid := by decide +kernel

theorem equal_rank_parent_invalid :
    evaluateSchedule [run 0 0 sku1, run 1 1 sku1 .none [0] 0] = .invalid := by decide +kernel

theorem missing_parent_invalid :
    evaluateSchedule [run 0 0 sku1 .none [7] 1] = .invalid := by decide +kernel

theorem duplicate_run_id_invalid :
    evaluateSchedule [run 0 0 sku1, run 0 1 sku1] = .invalid := by decide +kernel

theorem positions_not_increasing_invalid :
    evaluateSchedule [run 0 1 sku1, run 1 1 sku1] = .invalid := by decide +kernel

theorem cyclic_rework_not_reachable_on_valid_graph :
    ∀ id, ¬ ReworkReachable b4Runs id id :=
  acyclic_irrefl (by decide +kernel)

/-! ## Fail-closed `.unknown` -/

theorem unknown_lot_invalid : evaluateSchedule b5Unknown = .invalid := B5_unknown_invalid

/-- An `.unknown` lot reworked into a documented run makes the child `.invalid` too. -/
theorem unknown_parent_poisons_child :
    evaluateSchedule [run 0 0 skuUnknown, run 1 1 sku5 .none [0] 1] = .invalid := by
  decide +kernel

/-! ## Sanitation (21 CFR § 117.135(c)(3)) does not mean absence -/

theorem dryBrush_indeterminate : evaluateSchedule b5Dry = .indeterminate :=
  B5_dryBrush_indeterminate

theorem failed_swab_indeterminate : evaluateSchedule b5Failed = .indeterminate :=
  B5_failed_swab_indeterminate

theorem wash_wrong_allergen_indeterminate :
    evaluateSchedule [run 0 0 sku3, run 1 1 sku2 (.validatedWetWash [.treeNut .almond] true)] =
      .indeterminate := by
  decide +kernel

/-- Clearing walnut but not milk is enough before the almond bar (it contains milk). -/
theorem partial_wash_verified :
    evaluateSchedule [run 0 0 sku3, run 1 1 sku2 (.validatedWetWash [.treeNut .walnut] true)] =
      .verified := by
  decide +kernel

/-! ## Precautionary labeling never satisfies cross-contact control -/

theorem pal_indeterminate : evaluateSchedule b5Pal = .indeterminate :=
  B5_pal_indeterminate.1

theorem pal_same_as_without :
    evaluateSchedule b5Pal = evaluateSchedule [run 0 0 sku3, run 1 1 sku2] := by
  decide +kernel

/-- Even a full walnut declaration on the almond bar's label does not excuse unmitigated walnut
    residue: 21 CFR § 117.135(c)(2)(i) compares residue with the product's own allergens, and
    labeling (c)(2)(ii) is a separate obligation. -/
theorem label_declaration_does_not_excuse_residue :
    evaluateSchedule [run 0 0 sku3,
      ⟨1, "Line_A", 1, sku2, skuDirect sku2 ++ [.treeNut .walnut], [], .none, [], 0⟩] =
      .indeterminate := by
  decide +kernel

/-! ## Two-hop rework -/

theorem two_hop_missing_sesame : evaluateSchedule b4Runs = .indeterminate := B4_recall_trap.1

theorem one_hop_also_carries :
    Allergen.sesame ∈ effectiveDirect b4Runs (b4Runs[1]'(by decide)) := by decide +kernel

/-! ## Antichain lower bound, instantiated -/

theorem K2_bound (ctx sched : List ProductionRun) (st : LineState)
    (h : checkLineFrom ctx st sched = true) (hc : CoversAntichain ctx sched K2) :
    0 < changeoverWashCount sched :=
  B2_zero_wash_infeasible_all_orders ctx sched st h hc

theorem K3_bound (ctx sched : List ProductionRun) (st : LineState)
    (h : checkLineFrom ctx st sched = true) (hc : CoversAntichain ctx sched K3) :
    1 < changeoverWashCount sched :=
  B3_one_wash_infeasible_all_orders ctx sched st h hc

/-- Independent brute force: all `6! = 720` orders of SKU0..SKU5 at zero washes are unsafe. -/
def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

def zeroWash (xs : List AllergenSKU) : List ProductionRun :=
  xs.zipIdx.map (fun (s, i) => run i i s)

theorem perms6_count : (perms (skus7.take 6)).length = 720 := by decide +kernel

theorem all_720_zero_wash_orders_unsafe :
    ((perms (skus7.take 6)).all fun p =>
      !checkLineFrom (zeroWash p) emptyLineState (zeroWash p)) = true := by
  decide +kernel

/-- A duplicated set is not an antichain, and an antichain the catalog does not produce never
    yields `.infeasible`. -/
theorem duplicate_not_antichain : checkAntichain [skuDirect sku2, skuDirect sku2] = false := by
  decide +kernel

theorem uncovered_antichain_not_infeasible :
    evaluateScheduleWithAntichain 0 b1Runs K2 ≠ .infeasible := by decide +kernel

theorem one_wash_budget_not_enough_for_b3 :
    evaluateScheduleWithAntichain 1 b3Opt K3 = .infeasible := by decide +kernel

/-! ## Free-from claims and supplier cross-contact -/

/-- Supplier-declared sesame cross-contact on an almond lot clashes with its sesame-free claim. -/
def sku2SupplierSesame : AllergenSKU :=
  { sku2 with profile := .declared (skuDirect sku2) [.sesame] }

theorem supplier_cc_clashes_free_from :
    evaluateSchedule [run 0 0 sku2SupplierSesame] = .indeterminate := by decide +kernel

theorem walnut_history_blocks_tree_nut_free : evaluateSchedule b7Walnut = .indeterminate :=
  B7_walnut_history_blocks_free_from

/-! ## Dedicated versus washed lines -/

theorem dedicated_line_strict : StrictDedicatedSafe b7Dedicated := B7_dedicated_sound

theorem washed_line_not_strict :
    checkStrictDedicatedFree b7Milk (b7Milk[1]'(by decide)) = false := B7_washed_not_dedicated.2.1

/-- A run marked `.dedicatedLine` on a line that already ran milk is not strictly dedicated. -/
theorem dedicated_marker_after_milk_not_strict :
    checkStrictDedicatedSafe [run 0 0 sku1, run 1 1 sku1 .dedicatedLine] = false := by
  decide +kernel

/-! ## Tier 2 / Tier 3 rejections -/

theorem undesignated_line_invalid :
    evaluateDesignatedPlantSchedule [run 0 0 sku1 .none [] 0 "Line_C"] = .invalid := by
  decide +kernel

theorem padded_id_invalid :
    evaluateDesignatedPlantSchedule [run 0 0 { sku1 with id := " SKU1" }] = .invalid := by
  decide +kernel

theorem conflicting_sku_ids_invalid :
    evaluateDesignatedPlantSchedule
      [run 0 0 sku1, run 1 1 { sku1 with freeFromClaims := [] }] = .invalid := by
  decide +kernel

/-- A catalog SKU with a weakened free-from claim is rejected by the frozen Tier 3 check even
    though the generic schedule check passes. -/
theorem altered_sku_frozen_invalid :
    evaluateSchedule [run 0 0 { sku0 with freeFromClaims := [] }] = .verified ∧
    evaluateFrozenAllergenSchedule [run 0 0 { sku0 with freeFromClaims := [] }] = .invalid := by
  decide +kernel

end RobustFormulation.Phase9Regressions

/-! # Gate 3 remediation regressions -/

namespace RobustFormulation.Phase9Gate3
open RobustFormulation.AllergenGraph RobustFormulation.Phase9Witnesses
open RobustFormulation.Phase9Regressions (run)

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-! ## P9-01: same-line causal rework -/

theorem same_line_future_rework_invalid :
    evaluateSchedule [{ run 0 0 sku1 with reworkParents := [1], topoRank := 1 }, run 1 1 sku1] =
      .invalid := by
  decide +kernel

/-- Cross-line rework is allowed whatever the positions on the two lines. -/
theorem cross_line_rework_allowed :
    evaluateSchedule [run 0 5 sku1, run 1 0 sku1 .none [0] 1 "Line_B"] = .verified := by
  decide +kernel

/-! ## P9-G02: duplicate rework parents -/

theorem duplicate_parent_invalid :
    evaluateSchedule [run 0 0 sku1, run 1 1 sku1 .none [0, 0] 1] = .invalid := by
  decide +kernel

/-! ## P9-03 / P9-G03: antichain evaluator preconditions -/

theorem multiline_antichain_invalid :
    evaluateScheduleWithAntichain 0 [run 0 0 sku2, run 1 0 sku3 .none [] 0 "Line_B"] K2 =
      .invalid := by
  decide +kernel

theorem non_antichain_K_invalid :
    evaluateScheduleWithAntichain 0 [run 0 0 sku2] [skuDirect sku2, skuDirect sku2] =
      .invalid := by
  decide +kernel

/-- Two lines and the 3-element antichain `K₃`: at least one wash in total. -/
theorem K3_two_lines_bound (sched : List ProductionRun)
    (hl : ∀ r ∈ sched, r.line ∈ ["Line_A", "Line_B"]) (hs : checkScheduleSafe sched = true)
    (hc : CoversAntichain sched sched K3) : 1 ≤ changeoverWashCount sched := by
  have := multiline_antichain_wash_lower_bound sched ["Line_A", "Line_B"] K3 (by decide) hl hs
    (checkAntichain_sound K3_antichain) hc
  have hK : K3.length = 3 := rfl
  simp only [hK, List.length_cons, List.length_nil] at this
  omega

/-- The bound is attained: almond then walnut (washing almond) on `Line_A`, egg/wheat on
    `Line_B`. -/
def twoLineK3 : List ProductionRun :=
  [run 0 0 sku2, run 1 1 sku3 (.validatedWetWash [.treeNut .almond] true),
   run 2 0 sku6 .none [] 0 "Line_B"]

theorem twoLineK3_one_wash :
    checkScheduleSafe twoLineK3 = true ∧ changeoverWashCount twoLineK3 = 1 ∧
    checkAntichainCovered twoLineK3 K3 = true := by
  decide +kernel

/-! ## P9-04: label consistency -/

/-- A milk lot that its supplier says may contain sesame. -/
def skuCC : AllergenSKU := ⟨"CC", "milk_lot_sesame_cc", .declared [.milk] [.sesame], [], []⟩

theorem pal_matching_direct_indeterminate :
    evaluateSchedule [{ run 0 0 sku1 with palDeclared := [.milk] }] = .indeterminate := by
  decide +kernel

theorem pal_overlapping_free_from_indeterminate :
    evaluateSchedule [{ run 0 0 sku0 with palDeclared := [.peanut] }] = .indeterminate := by
  decide +kernel

theorem label_overlapping_free_from_indeterminate :
    evaluateSchedule [{ run 0 0 sku0 with declaredLabel := [.peanut] }] = .indeterminate := by
  decide +kernel

theorem supplier_cc_missing_from_pal_indeterminate :
    evaluateSchedule [run 0 0 skuCC] = .indeterminate := by
  decide +kernel

theorem supplier_cc_covered_by_pal_verified :
    evaluateSchedule [{ run 0 0 skuCC with palDeclared := [.sesame] }] = .verified := by
  decide +kernel

/-- Cross-contact safety is still independent of the "may contain" statement. -/
theorem pal_still_does_not_excuse_cross_contact :
    checkCrossContactSafe [run 0 0 sku3, run 1 1 sku2] (afterRun [run 0 0 sku3, run 1 1 sku2]
        emptyLineState (run 0 0 sku3)) { run 1 1 sku2 with palDeclared := [.treeNut .walnut] } =
      false := by
  rw [pal_does_not_excuse_cross_contact]
  decide +kernel

/-! ## P9-05 / P9-G01: strict dedicated line, `Line_B` policy, shift chaining -/

theorem lineB_sesame_bar_tier2_indeterminate :
    evaluateDesignatedPlantSchedule [run 0 0 sku5 .none [] 0 "Line_B"] = .indeterminate := by
  decide +kernel

theorem lineB_sesame_bar_tier3_indeterminate :
    evaluateFrozenAllergenSchedule [run 0 0 sku5 .none [] 0 "Line_B"] = .indeterminate := by
  decide +kernel

/-- A record forged with the id of B7's dedicated run but another SKU. -/
def forgedRun : ProductionRun := ⟨0, "Line_B", 0, sku5, skuDirect sku5, [], .dedicatedLine, [], 0⟩

theorem forged_run_not_strict : checkStrictDedicatedFree b7Dedicated forgedRun = false := by
  decide +kernel

theorem unknown_run_not_strict :
    checkStrictDedicatedFree b5Unknown (b5Unknown[0]'(by decide)) = false := by
  decide +kernel

/-- Walnut on shift 1, almond on shift 2 with no wash: the second shift alone looks clean, but
    chained from shift 1's final state it fails. -/
def shiftCtx : List ProductionRun := [run 0 0 sku3, run 1 1 sku2]

theorem two_shift_chaining :
    checkLineFrom shiftCtx emptyLineState [run 1 1 sku2] = true ∧
    checkLineFrom shiftCtx (finalLineState shiftCtx emptyLineState [run 0 0 sku3])
      [run 1 1 sku2] = false ∧
    evaluateLineScheduleFrom shiftCtx emptyLineState "Line_A" = .indeterminate := by
  decide +kernel

theorem two_shift_concat_iff :
    checkLineFrom shiftCtx emptyLineState ([run 0 0 sku3] ++ [run 1 1 sku2]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact absurd ((line_concat_iff_continue _ _ _ _).1 h).2 (by decide +kernel)

/-! ## P9-06: possible supplier cross-contact carried on equipment -/

def skuPlain : AllergenSKU := ⟨"P", "plain_milk_bar", .declared [.milk] [], [], []⟩

def ccRun : ProductionRun := { run 0 0 skuCC with palDeclared := [.sesame] }

theorem unwashed_cc_blocks_free_from :
    evaluateSchedule [ccRun, run 1 1 sku1] = .indeterminate := by decide +kernel

theorem dryBrush_cc_blocks_free_from :
    evaluateSchedule [ccRun, run 1 1 sku1 .dryBrush] = .indeterminate := by decide +kernel

theorem unwashed_cc_requires_pal :
    evaluateSchedule [ccRun, run 1 1 skuPlain] = .indeterminate ∧
    evaluateSchedule [ccRun, { run 1 1 skuPlain with palDeclared := [.sesame] }] = .verified := by
  decide +kernel

/-- A passing sesame wash moves the possible cross-contact into below-LOD history: still no
    sesame-free claim, but no "may contain" needed. -/
theorem washed_cc_history :
    evaluateSchedule [ccRun, run 1 1 sku1 (.validatedWetWash [.sesame] true)] = .indeterminate ∧
    evaluateSchedule [ccRun, run 1 1 skuPlain (.validatedWetWash [.sesame] true)] = .verified := by
  decide +kernel

/-! ## P9-09: isolated two-hop rework control -/

def skuSesameLot : AllergenSKU := ⟨"S", "sesame_paste_lot", .declared [.sesame] [], [], []⟩
def skuMilkLot : AllergenSKU := ⟨"M", "milk_lot", .declared [.milk] [], [], []⟩
def skuAlmondLot : AllergenSKU := ⟨"A", "almond_lot", .declared [.treeNut .almond] [], [], []⟩

def b4Isolated (lastLabel : List Allergen) : List ProductionRun :=
  [run 0 0 skuSesameLot,
   ⟨1, "Line_A", 1, skuMilkLot, [.milk, .sesame], [], .none, [0], 1⟩,
   ⟨2, "Line_A", 2, skuAlmondLot, lastLabel, [], .none, [1], 2⟩]

def b4IsolatedFail : List ProductionRun := b4Isolated [.treeNut .almond, .milk]
def b4IsolatedPass : List ProductionRun := b4Isolated [.treeNut .almond, .milk, .sesame]

/-- The only failing rule is the undeclared sesame carried two hops into run 2. -/
theorem b4_isolated_fail :
    evaluateSchedule b4IsolatedFail = .indeterminate ∧
    Allergen.sesame ∈ effectiveDirect b4IsolatedFail (b4IsolatedFail[2]'(by decide)) ∧
    Allergen.sesame ∉ (b4IsolatedFail[2]'(by decide)).declaredLabel := by
  decide +kernel

theorem b4_isolated_pass : evaluateSchedule b4IsolatedPass = .verified := by decide +kernel

/-! ## P9-11: catalog coverage versus the empty schedule -/

theorem covers_catalog_b1_b3 :
    checkCoversCatalog [sku0, sku1, sku2, sku4, sku5] b1Runs = true ∧
    checkCoversCatalog (skus7.take 6) b2Opt = true ∧
    checkCoversCatalog skus7 b3Opt = true := by
  decide +kernel

theorem empty_schedule_safe_but_uncovered :
    checkScheduleSafe [] = true ∧ checkCoversCatalog skus7 [] = false := by
  decide +kernel

/-! ## P9-GATE3-R01: "may contain" scoped to unresolved possible exposure -/

/-- A lot with no direct allergens whose supplier says it may contain sesame. -/
def skuSesameCC : AllergenSKU := ⟨"SC", "plain_lot_sesame_cc", .declared [] [.sesame], [], []⟩

def r01Src : ProductionRun := { run 0 0 skuSesameCC with palDeclared := [.sesame] }

/-- Case A: unwashed equipment carry-over into a run that already contains sesame. The redundant
    "may contain sesame" stays blocked; without it the run is compliant. -/
theorem r01_caseA_carryover_overlap :
    evaluateSchedule [r01Src, run 1 1 sku5] = .verified ∧
    evaluateSchedule [r01Src, { run 1 1 sku5 with palDeclared := [.sesame] }] =
      .indeterminate := by
  decide +kernel

/-- A lot that contains sesame and whose supplier also flags sesame cross-contact. -/
def skuSesameBoth : AllergenSKU :=
  ⟨"SB", "sesame_lot_sesame_cc", .declared [.sesame] [.sesame], [], []⟩

/-- Case B: single-run overlap of direct and supplier cross-contact. -/
theorem r01_caseB_single_run_overlap :
    evaluateSchedule [run 0 0 skuSesameBoth] = .verified ∧
    evaluateSchedule [{ run 0 0 skuSesameBoth with palDeclared := [.sesame] }] =
      .indeterminate := by
  decide +kernel

/-- Case C: cross-line rework of the supplier-CC lot into the sesame trail bar. -/
theorem r01_caseC_cross_line_rework_overlap :
    evaluateSchedule [r01Src, run 1 0 sku5 .none [0] 1 "Line_C"] = .verified ∧
    evaluateSchedule [r01Src, { run 1 0 sku5 .none [0] 1 "Line_C" with palDeclared := [.sesame] }] =
      .indeterminate := by
  decide +kernel

/-- Non-overlap control: possible sesame on the equipment reaching a milk bar still needs
    "may contain sesame", and a sesame-free claim stays blocked whatever the statement says. -/
theorem r01_non_overlap_control :
    evaluateSchedule [r01Src, run 1 1 skuPlain] = .indeterminate ∧
    evaluateSchedule [r01Src, { run 1 1 skuPlain with palDeclared := [.sesame] }] = .verified ∧
    evaluateSchedule [r01Src, run 1 1 sku1] = .indeterminate ∧
    evaluateSchedule [r01Src, { run 1 1 sku1 with palDeclared := [.sesame] }] = .indeterminate ∧
    evaluateSchedule [r01Src, { run 1 1 sku1 with palDeclared := [.sesame, .peanut] }] =
      .indeterminate := by
  decide +kernel

def skuSesamePeanutCC : AllergenSKU :=
  ⟨"SP", "plain_lot_sesame_peanut_cc", .declared [] [.sesame, .peanut], [], []⟩
def skuMilkSesame : AllergenSKU := ⟨"MS", "milk_sesame_bar", .declared [.milk, .sesame] [], [], []⟩

def r01MixedSrc : ProductionRun :=
  { run 0 0 skuSesamePeanutCC with palDeclared := [.sesame, .peanut] }

/-- Mixed overlap: sesame is already direct, peanut is unresolved. -/
theorem r01_mixed_overlap :
    evaluateSchedule [r01MixedSrc, run 1 1 skuMilkSesame] = .indeterminate ∧
    evaluateSchedule [r01MixedSrc, { run 1 1 skuMilkSesame with palDeclared := [.peanut] }] =
      .verified ∧
    evaluateSchedule
      [r01MixedSrc, { run 1 1 skuMilkSesame with palDeclared := [.sesame, .peanut] }] =
      .indeterminate := by
  decide +kernel

/-- The canonical labeling for Case A's second run has an empty "may contain" statement and is
    compliant. -/
theorem r01_caseA_pal_witness :
    let ctx := [r01Src, run 1 1 sku5]
    let st := afterRun ctx emptyLineState r01Src
    (palWitness ctx st (run 1 1 sku5)).palDeclared = [] ∧
    checkRunCompliant ctx st (palWitness ctx st (run 1 1 sku5)) = true := by
  decide +kernel

/-! ## WR-01: combined same-line order + cross-line rework causality -/

/-- On `Line_A`, run 0 precedes run 2; rework needs 2 before 1 before 0. -/
def wr01Back : List ProductionRun :=
  [⟨0, "Line_A", 0, sku0, [], [], .none, [1], 2⟩,
   ⟨1, "Line_B", 0, sku0, [], [], .none, [2], 1⟩,
   ⟨2, "Line_A", 1, sku0, [], [], .none, [], 0⟩]

/-- Feasible interleaving `A0 → B0 → B1 → A1` with rework `A0 → B0` and `B1 → A1`. -/
def wr01Interleaved : List ProductionRun :=
  [⟨0, "Line_A", 0, sku0, [], [], .none, [], 0⟩,
   ⟨1, "Line_B", 0, sku0, [], [], .none, [0], 1⟩,
   ⟨2, "Line_B", 1, sku0, [], [], .none, [], 0⟩,
   ⟨3, "Line_A", 1, sku0, [], [], .none, [2], 1⟩]

/-- The WR-01 loop passes the direct same-line check but is now `.invalid` at Tiers 1–3. -/
theorem wr01_back_invalid :
    checkSameLineReworkCausal wr01Back = true ∧ checkCombinedAcyclic wr01Back = false ∧
    evaluateSchedule wr01Back = .invalid ∧
    evaluateDesignatedPlantSchedule wr01Back = .invalid ∧
    evaluateFrozenAllergenSchedule wr01Back = .invalid := by
  decide +kernel

/-- The WR-01 loop admits no causal order at all. -/
theorem wr01_back_no_causal_order : ¬ CombinedCausalOrder wr01Back := by
  intro h
  have h0 : (wr01Back[0]'(by decide)) ∈ wr01Back := List.getElem_mem _
  have h1 : (wr01Back[1]'(by decide)) ∈ wr01Back := List.getElem_mem _
  have h2 : (wr01Back[2]'(by decide)) ∈ wr01Back := List.getElem_mem _
  exact combinedCausal_no_cycle h _
    (.trans (.line h0 h2 rfl (by decide))
      (.trans (.rework 2 h1 h2 (by decide) rfl) (.rework 1 h0 h1 (by decide) rfl)))

/-- Cross-line rework that interleaves without a loop stays `.verified` at Tiers 1–3. -/
theorem wr01_interleaved_verified :
    checkCombinedAcyclic wr01Interleaved = true ∧
    evaluateSchedule wr01Interleaved = .verified ∧
    evaluateDesignatedPlantSchedule wr01Interleaved = .verified ∧
    evaluateFrozenAllergenSchedule wr01Interleaved = .verified := by
  decide +kernel

theorem wr01_interleaved_causal_order : CombinedCausalOrder wr01Interleaved :=
  checkCombinedAcyclic_sound (by decide +kernel)

/-- Empty schedules and every frozen benchmark keep a combined causal order. -/
theorem wr01_benchmarks_acyclic :
    checkCombinedAcyclic [] = true ∧ checkCombinedAcyclic b1Runs = true ∧
    checkCombinedAcyclic b4Runs = true ∧ checkCombinedAcyclic b7Milk = true := by
  decide +kernel

/-! ## WR-09: "Contains" and "may contain" are disjoint, and "Contains" names only effective
direct allergens (Bryan Decision 1) -/

/-- SKU0 on `Line_B` stating both "Contains milk" and "May contain milk". -/
def wr09Overlap : ProductionRun := ⟨0, "Line_B", 0, sku0, [.milk], [.milk], .dedicatedLine, [], 0⟩

/-- SKU0 on `Line_B` with an unmodeled extra "Contains milk" and no "may contain". -/
def wr09Ghost : ProductionRun := ⟨0, "Line_B", 0, sku0, [.milk], [], .dedicatedLine, [], 0⟩

/-- The same run labeled exactly by its (empty) direct allergens. -/
def wr09Exact : ProductionRun := ⟨0, "Line_B", 0, sku0, [], [], .dedicatedLine, [], 0⟩

theorem wr09_overlap_indeterminate :
    checkLabelConsistent [wr09Overlap] wr09Overlap = false ∧
    evaluateSchedule [wr09Overlap] = .indeterminate ∧
    evaluateDesignatedPlantSchedule [wr09Overlap] = .indeterminate ∧
    evaluateFrozenAllergenSchedule [wr09Overlap] = .indeterminate := by
  decide +kernel

theorem wr09_ghost_indeterminate :
    checkLabelConsistent [wr09Ghost] wr09Ghost = false ∧
    evaluateSchedule [wr09Ghost] = .indeterminate ∧
    evaluateDesignatedPlantSchedule [wr09Ghost] = .indeterminate ∧
    evaluateFrozenAllergenSchedule [wr09Ghost] = .indeterminate := by
  decide +kernel

/-- Cross-contact safety is unchanged by either label: WR-09 is purely a labeling rule. -/
theorem wr09_cross_contact_independent :
    checkCrossContactSafe [wr09Overlap] emptyLineState wr09Overlap =
      checkCrossContactSafe [wr09Exact] emptyLineState wr09Exact ∧
    checkCrossContactSafe [wr09Ghost] emptyLineState wr09Ghost =
      checkCrossContactSafe [wr09Exact] emptyLineState wr09Exact := by
  decide +kernel

theorem wr09_exact_verified :
    checkLabelConsistent [wr09Exact] wr09Exact = true ∧
    evaluateFrozenAllergenSchedule [wr09Exact] = .verified := by
  decide +kernel

/-! ## WR-08: a supplier advisory needs a "may contain" statement, not a wash -/

def wr08Oats : AllergenSKU := ⟨"cc", "oats", .declared [] [.sesame], [], []⟩

theorem wr08_oats_pal_verified :
    evaluateSchedule [⟨0, "Line_A", 0, wr08Oats, [], [], .none, [], 0⟩] = .indeterminate ∧
    evaluateDesignatedPlantSchedule [⟨0, "Line_A", 0, wr08Oats, [], [.sesame], .none, [], 0⟩] =
      .verified ∧
    changeoverWashCount [⟨0, "Line_A", 0, wr08Oats, [], [.sesame], .none, [], 0⟩] = 0 := by
  decide +kernel

end RobustFormulation.Phase9Gate3
