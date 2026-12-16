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
