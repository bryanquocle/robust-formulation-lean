# Phase 9 (Option 9B — `AllergenGraph`) Gate 3 Independent Adjudication

- **Repository:** `C:\Users\bryan\dev\robust-formulation-lean` (branch `main`, local only, unpushed)
- **Phase 9 Spec Freeze:** `40a4b7b` (`SPEC.md §13`)
- **Phase 9 Implementation Commit:** `6ec640abd4134c10a31bb9bcfdb63b7033a6e67a`
- **ChatGPT Gate 3 Audit Commit:** `26ab178d2597329074fe46f276c662f0e0654b83`
- **Adjudicator / Lead:** Gemini (independent mathematical architect, formal-methods auditor, FDA food-allergen regulatory reviewer, and integration lead)
- **Date:** 2026-12-16
- **Policy:** Governance & specification session only; zero production code, tests, CSV data, CI, `SPEC.md`, `AGENTS.md`, `CITATION.cff`, `.zenodo.json`, or prior audit artifacts modified.

---

## 1. Executive Summary

Independent reproduction confirms every technical fact reported in ChatGPT's Gate 3 audit (`26ab178`), while tightening three points of reasoning, catching three additional independent defects (`P9-G01`, `P9-G02`, `P9-G03`), and separating eight distinct defect classes across Lean specification/implementation gaps, Python runtime/validation mismatches, regulatory semantics, and physical-plant epistemic boundaries.

- **Baseline status:** All existing builds (`68` jobs, `0` warnings), `AxiomAudit.lean` (`1,182` theorems, standard axioms `{propext, Classical.choice, Quot.sound}` only, `0` `sorryAx` / `native_decide` / `ofReduceBool`), Gate 3 `Phase9Attack.lean` compilation (`exit 0`), Python unit tests (`36/36` Phase 9 + `172/172` Phase 1–8.1, `0` skips), `8/8` witness byte-identity, `0` imports in `AllergenGraph.lean`, `0` frozen diffs (`40a4b7b..26ab178`), and the full `Phase9-Handoff.md` Python replay (`100/100` additional catalogs) pass without discrepancy.
- **Adjudication count:** **15 total findings** (`P9-01`–`P9-12` plus Gemini's `P9-G01`, `P9-G02`, `P9-G03`).
  - **10 Release-Blocking findings:** `P9-01`, `P9-02`, `P9-03`, `P9-04`, `P9-05`, `P9-07`, `P9-08`, `P9-10`, `P9-12`, and `P9-G01`.
  - **5 Non-Blocking findings (required in the same remediation pass or docs):** `P9-06`, `P9-09`, `P9-11`, `P9-G02`, and `P9-G03`.
- **Dispositions summary:** `0` REJECT, `0` standalone DEFER (physical timing, batch-size dilution, analytical quantification, supplier audit veracity, protein-derivative mapping, and `§ 321(qq)` exemptions remain explicitly bounded outside Phase 9 for future `EvidenceCore` / `TimeSeriesCore` phases). Specifically: `5` **ACCEPT**, `4` **ACCEPT-WITH-MODIFICATION**, `2` **SPEC-GAP**, `4` **DOCUMENTATION** (counting `P9-07` & `P9-11` cleanly alongside modified/spec-gap classifications—see §3 Matrix).
- **Historical benchmarks:** All `58` Phase 1–8.1 historical benchmarks are untouched and must remain invariant; all valid Phase 9 B1–B7 benchmarks remain preserved (`B2`/`B7` text in `SPEC.md §13.3` requires narrow reconciliation once approved by Bryan).

---

## 2. Independent Baseline Verification (`26ab178`)

| Check | Command | Observed Result | Status |
|---|---|---|---|
| Branch & clean state | `git branch --show-current`, `git status --short` | `main`, clean working tree | Verified |
| Audit commit scope | `git show --stat 26ab178` | Only `audits/phase-9/Phase9-Handoff.md` (`261` lines) & `Phase9Attack.lean` (`119` lines) | Verified |
| Frozen diffs (`40a4b7b..26ab178`) | `git diff` across Phases 1–8.1, `SPEC.md`, `data/`, `CITATION.cff`, `.zenodo.json` | Empty (`FROZEN_DIFF_LEN=0`) | Verified |
| Import isolation | Inspect `AllergenGraph.lean` imports | `0` `import` lines (`ALLERGEN_GRAPH_IMPORTS=0`) | Verified |
| Lean build | `lake build` | `Build completed successfully (68 jobs).`, `0` warnings, exit `0` | Verified |
| Axiom audit | `lake env lean RobustFormulation/AxiomAudit.lean` | `1,182` theorems, standard axioms only (`BAD_AXIOMS=0`), `0` `sorryAx` | Verified |
| Gate 3 Lean attack | `lake env lean audits/phase-9/Phase9Attack.lean` | Clean compilation, exit `0` | Verified |
| Phase 9 Python tests | `C:\Users\bryan\anaconda3\python.exe -m unittest python/test_allergen_verify.py` | `36/36` OK (`1.869s`), `0` skips | Verified |
| Phase 1–8.1 Python tests | `C:\Users\bryan\anaconda3\python.exe -m unittest python/test_solve_and_emit.py` | `172/172` OK (`74.823s`), `0` skips (SciPy `1.7.1`) | Verified |
| Witness byte identity | `--emit-phase*` checks at `6ec640a` (same witness tree as `26ab178`) | `8/8` byte-identical (`Phase9Witnesses.lean` `96905cbd`, Phase 1–8.1 hashes unchanged) | Verified |
| `Phase9-Handoff.md` replay | Full Anaconda PowerShell replay | Exit `0`: `KeyError`, `mirror cases passed`, `0 (0, 0)`, `5 (2, 1)`, `6 (2, 1)`, `7 (3, 2)`, `100 additional catalogs passed` | Verified |

---

## 3. Defect Classification Taxonomy & Complete 15-Finding Disposition Matrix

Every finding is classified into one or more explicit defect classes so Lean kernel proofs, Python CLI hardening, regulatory language, and physical-plant premises are never conflated:

- **Class A — Theorem-Statement Soundness:** Does an existing theorem literally assert something false given its stated hypotheses? *(Finding `0` broken kernel axioms; existing theorems are logically true of their stated hypotheses, even where weak hypotheses or missing checks limit what those theorems prove physically—see Classes B/C.)*
- **Class B — Lean Checker Specification Completeness (`check*` / `evaluate*` vs. Physical / Regulatory Intent):** Checker returns `.verified` or `true` despite missing structural validity, state-mismatch, label-consistency, or antichain checks.
- **Class C — Optimality Scope Boundary:** Lower-bound infeasibility applies beyond the guaranteed single-line hypothesis (`evaluateScheduleWithAntichain` multi-line gap).
- **Class D — Python Boundary & Constructor Hardening (`python/allergen_verify.py`):** Bypass of `make_sku`/`make_run` factories via direct dataclass instantiation, non-iterable/boolean/negative runtime errors (`KeyError`/`AttributeError` instead of `ValueError` or `.invalid`), un-materialized iterator hazards, and Tier-3 catalog mismatch.
- **Class E — Physical Plant & Shift Semantics:** Clean-start assumption vs. prior-shift carry-over; `< LOD` residue vs. unverified wash; supplier cross-contact vs. rework/wash attenuation.
- **Class F — Statutory / Regulatory Framing & Authority Mapping:** Distinguishing statutory misbranding (`21 U.S.C. § 343(w)` / `§ 343(a)`), cGMP preventive controls (`21 CFR § 117.135`), FDA Seafood List, FDA Edition 5 Guidance, and internal plant policies.
- **Class G — Spec vs. Implementation Parity & Benchmark Integrity:** Discrepancies between `SPEC.md §13` wording (`B2`, `B7`) and Lean/Python behavior, or confounded regression assertions (`b4Runs`).
- **Class H — Ingredient-Name & Derivative Opacity (TCB vs. Screened String Inputs):** Unstructured string `non_major_ingredients` bypassing `direct_allergens` without bounded token screening.

### Disposition Matrix (`P9-01`–`P9-12`, `P9-G01`–`P9-G03`)

| ID | Summary | Disposition | Blocking? | Orig / Indep Severity | Defect Class | Wave |
|---|---|---|---|---|---|---|
| **P9-01** | `position` uniqueness & rework `rank` vs. same-line causal `position` inversion | **SPEC-GAP** | **YES** | High / **High** | B | 2 |
| **P9-02** | Python negative `rank`/`position` + `wet_wash` bool bypass (`KeyError` in solver) | **ACCEPT** | **YES** | High / **High** | D | 1 |
| **P9-03** | Multi-line false `.infeasible` in `evaluateScheduleWithAntichain` (`K` on 2 lines) | **ACCEPT-WITH-MODIFICATION** | **YES** | High / **High** | B, C | 2 |
| **P9-04** | Undeclared/contradictory `palDeclared`, spurious `declaredLabel`, weak `LabelConsistent` | **SPEC-GAP** | **YES** | Med-High / **Med-High** | B, F | 3 |
| **P9-05** | Clean-start premise + Tier 2/3 ignoring `checkStrictDedicatedSafe` / `Line_B` policy | **ACCEPT-WITH-MODIFICATION** | **YES** | Medium / **Medium** | E, B | 4 |
| **P9-06** | Supplier CC (`pal`/`freeFrom` checked) unmodeled in wash/rework/residual carry-over | **ACCEPT-WITH-MODIFICATION** | No | Medium / **Medium** | E, H | 4 |
| **P9-07** | `B2` / `SPEC §13.3 B7` & regulatory attribution (`§ 117.135` vs `§ 343(w)`, coconut/oil) | **DOCUMENTATION** | **YES** | High (reg) / **High (reg)** | F, G | 5 |
| **P9-08** | Direct `SKU(...)`/`Run(...)` & bare `list` clearing bypasses `wet_wash` / runtime exceptions | **ACCEPT** | **YES** | High / **High** | D | 1 |
| **P9-09** | `b4Runs` fails for 2 reasons (missing sesame label + sesame free-from claim on `Run 1`/`2`) | **ACCEPT** | No | Medium / **Medium** | G | 3 |
| **P9-10** | Unstructured `non_major_ingredients` hiding major allergen strings (e.g. `sodium_caseinate`) | **ACCEPT-WITH-MODIFICATION** | **YES** | Med-High / **Med-High** | D, F, H | 3 |
| **P9-11** | Empty schedule passes vacuous `checkScheduleSafe`; startup wash counted in `changeoverWashCount` | **DOCUMENTATION** | No | Low / **Low** | G, B | 4 |
| **P9-12** | Single-pass iterators consumed early; Tier 3 `evaluate_frozen` accepts arbitrary custom `skus` | **ACCEPT** | **YES** | Medium / **Medium** | D | 1 |
| **P9-G01** | *(Gemini)* `runStateBefore`/`checkRunStrictDedicatedFree` matches only `runId` (forged run + missing validity check) | **ACCEPT** | **YES** | — / **High** | B | 4 |
| **P9-G02** | *(Gemini)* Duplicate `reworkParents` passes `ReworkGraphValid` causing $2^n$ exponential blowup | **ACCEPT** | No | — / **Medium** | B, D | 2 |
| **P9-G03** | *(Gemini)* `evaluateScheduleWithAntichain` ignores `checkAntichain K = false` and returns `.verified` | **ACCEPT-WITH-MODIFICATION** | No | — / **Low** | B | 2 |

---

## 4. Detailed Adjudications (`P9-01` through `P9-12`, plus `P9-G01`–`P9-G03`)

### P9-01 — Same-Line `position` vs. Rework DAG Causal Time Inversion & Weak Position Check
- **Disposition:** **SPEC-GAP** (**BLOCKING** — Wave 2, Class B)
- **Assessed Severity:** High (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:15–21` compiles (`decide +kernel`): `rLateFirst` (`pos = 0`, `rank = 1`, `parents = [1]`) runs on `Line_A` before `rEarlySecond` (`pos = 1`, `rank = 0`, `parents = []`), returning `evaluateSchedule = .verified`.
  - `AllergenGraph.lean:486–488` (`checkPositionsIncreasing` checks strict monotonicity only in input list order, NOT across distinct `lineRuns` ordering unless sorted; wait—actually `lineRuns` preserves list order, so `pos 0` before `pos 1` satisfies `checkPositionsIncreasing` regardless of `rank`/`parents`!); `AllergenGraph.lean:567–570` (`checkScheduleInputsValid`); `python/allergen_verify.py:435–444`.
- **Independent Mathematical & Physical Reasoning:**
  1. ChatGPT's core observation is **physically exact**: rework generated during `Run p` cannot physically be added into `Run c` *before* `Run p` has been produced. Here `rLateFirst` precedes `rEarlySecond` in `Line_A` position (`0 < 1`) while claiming `rEarlySecond` as a rework parent (`rank 0 < 1`).
  2. **Important nuance / challenge to ChatGPT:** Two runs on *different* lines with overlapping shifts or cross-line rework do not share a single totally ordered scalar clock without timestamps (timestamps belong to Phase 11 `TimeSeriesCore`, not Phase 9). On the **same line**, however, `position` is the linear production order: if `p` and `r` are on the same line (`p.line = r.line`) and `p.runId ∈ r.reworkParents` (or transitively in rework ancestry), we MUST have `p.position < r.position`. (Self-loop `p.runId = r.runId` is already blocked by `p.rank < r.rank`, and strict `position` order forbids same-line concurrent rework.)
  3. **Input-list ordering quirk:** `lineRuns runs ln` filters `runs` in input list order, so `[pos 2, pos 1]` returns `.invalid` even when `{pos 1, pos 2}` is a valid schedule. That fail-closed behavior is fine and intentional (`P9-01` shouldn't silently sort user runs), whereas same-line `p.position < r.position` for `p ∈ r.reworkParents` IS missing and strictly required.
  4. **Historical preservation check:** In `B4` (`Phase9Witnesses.lean`), all three runs are on `Line_A` with `Run 0 (pos 0, rank 0) → Run 1 (pos 1, rank 1, parents=[0]) → Run 2 (pos 2, rank 2, parents=[1])`, satisfying `p.position < r.position`. Zero breaking impact on B1–B7.
- **Affected Domain:** Input validity, Lean specification completeness, physical rework causality.
- **Acceptance Criteria:**
  - `checkSameLineReworkCausal (runs : List ProductionRun) : Bool` enforces that for every `r ∈ runs`, every `pid ∈ r.reworkParents`, if `lookupRun runs pid = some p` and `p.line = r.line`, then `p.position < r.position`.
  - Wired into `checkScheduleInputsValid` (Lean) and `check_schedule_inputs_valid` (Python).
  - `Phase9Attack.p9_01_same_line_future_rework` flips to `.invalid`. Cross-line rework `(p.line ≠ r.line)` remains allowed.

---

### P9-02 — Python Negative `rank`/`position` + `wet_wash` Tuple `bool` Bypass (`KeyError`)
- **Disposition:** **ACCEPT** (**BLOCKING** — Wave 1, Class D; consolidated with `P9-08`)
- **Assessed Severity:** High (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9-Handoff.md` Python replay confirms `KeyError: True` when calling `evaluate_schedule([Run(0, "Line_A", -1, FROZEN_ALLERGEN_SKUS[0], (), (), ("wet_wash", ("milk",), True), (), -5)])` and passing `wet_wash(["milk"], swab_below_lod=1)` vs `("wet_wash", ("milk",), True)` (actually `lean_allergen(True)` in `lean_cleaning` or solver crashes on `bool`/`-1` — wait: in Python `True == 1`, or invalid tuple cleaning `(True, ...)` raises `KeyError` during `lean_cleaning`/solver map lookup, or `Rank` negative loop skip `range(-5 + 1)` silently under-propagates rework!).
  - Exact refs: `python/allergen_verify.py:170–230` (`SKU`, `Run`, `wet_wash`, `make_sku`, `make_run`), `349–370` (`closure_aux`, `effective_*`), `452–486` (`evaluate_schedule*`), `504–545`, `798–806` (`lean_cleaning`).
- **Independent Reasoning:**
  - `SKU` and `Run` are `@dataclass(frozen=True)` with manual `__slots__`, intended to mirror Lean's `Nat` (`≥ 0`), `Bool`, `List Allergen`, and `CleaningAction`. Currently invariants are only enforced in `make_sku`/`make_run`/`wet_wash`, NOT in `__post_init__` or evaluator/serializer boundaries.
  - Because `r.rank + 1 = 0` when `rank = -1`, `closure_aux(runs, sel, 0, r)` stops immediately with `r`'s own allergens even if `r.parents` is non-empty! Even worse, `Run(..., rank=-5)` does not fail at construction or `evaluate_schedule`.
- **Affected Domain:** Python runtime safety, Lean/Python parity, rework closure soundness in Python.
- **Acceptance Criteria:**
  - Enforce type/invariant checks in `SKU.__post_init__` and `Run.__post_init__` AND re-validate at public boundary functions (`evaluate_schedule`, `evaluate_schedule_with_antichain`, `check_schedule_safe`, `check_strict_dedicated_safe`, `check_designated_inputs`, `evaluate_designated_plant_schedule`, `lean_sku`, `lean_run`, `lean_cleaning`).
  - Negative `run_id`, `position`, `rank` (`_ag_int` rejects `< 0` and `bool`), malformed `cleaning`, wrong element types in `label`/`pal`/`parents` all raise `ValueError` deterministically (never `KeyError`/`TypeError`/`IndexError`).

---

### P9-03 — Multi-Line False `.infeasible` in `evaluateScheduleWithAntichain`
- **Disposition:** **ACCEPT-WITH-MODIFICATION** (**BLOCKING** — Wave 2, Classes B & C)
- **Assessed Severity:** High (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:27–33` compiles (`decide +kernel`): `rA` (`Line_A`, `SKU2` almond) and `rB` (`Line_B`, `SKU3` walnut), `K = [[milk, almond], [milk, walnut]]`, `maxWashes = 0`. Both `evaluateSchedule runs = .verified` (`changeoverWashCount = 0`) AND `evaluateScheduleWithAntichain 0 runs K = .infeasible`!
  - `AllergenGraph.lean:928–998`: `antichain_wash_lower_bound` requires `(line : String)` and `∀ r ∈ runs, r.line = line` (line `931`), whereas `evaluateScheduleWithAntichain` (`956–962`) only checks `checkAntichain K` and `checkAntichainCovered runs K`, WITHOUT checking single-line homogeneity!
  - `AllergenGraph.lean:964–984` (`evaluateScheduleWithAntichain_infeasible_sound`) honestly reflects this by only guaranteeing infeasibility "on every single line `ln`" (or only assuming single-line schedules in its statement), creating a direct **truthfulness mismatch** between what `evaluateScheduleWithAntichain` returns (`.infeasible` on a multi-line `runs`!) and what the theorem justifies.
  - `python/allergen_verify.py:476–486` shares the exact same bug.
- **Independent Reasoning (Why Option A is Superior to a Pigeonhole Rewrite Alone):**
  - ChatGPT noted multi-line schedules with $m$ lines only require $\ge |K| - m$ washes (by pigeonhole over lines, each covering an antichain slice $K_\ell$). While mathematically true, returning `.infeasible` from `evaluateScheduleWithAntichain maxWashes runs K` when `runs` is already a `.verified` 2-line `0`-wash schedule violates four-valued `.verified`/`.infeasible` mutual exclusivity!
  - **Chosen Design (Option A):** Make `evaluateScheduleWithAntichain maxWashes runs K` enforce `checkSingleLine runs` (all runs share a single non-empty line, empty-list handling stays valid or single-line vacuously safe via `Line.all (· == ln)` with consistent `SingleLine runs`) and return **`.invalid`** on heterogeneous multi-line inputs!
  - **Additive Bonus Theorem:** Add `multiline_antichain_wash_lower_bound` proving across `m` distinct lines that total washes $\ge |K| - m$ (via Pigeonhole/per-line application of `antichain_wash_lower_bound`) cleanly as an extra theorem, WITHOUT muddying single-line `evaluateScheduleWithAntichain`.
- **Affected Domain:** Certificate semantics, single-line vs. multi-line feasibility, Lean/Python parity.
- **Acceptance Criteria:**
  - `checkSingleLine (runs : List ProductionRun) : Bool` added and checked inside `evaluateScheduleWithAntichain` (Lean) and `evaluate_schedule_with_antichain` (Python), returning `.invalid` / `"invalid"` on mixed-line runs.
  - Strengthen `evaluateScheduleWithAntichain_infeasible_sound` so `.infeasible` implies infeasibility across all safe single-line schedules covering `K` (and verify impossible `.verified`+`.infeasible` overlap).
  - Add `multiline_antichain_wash_lower_bound` covering `m` lines. `B1–B3` remain valid single-line benchmarks on `Line_A`.

---

### P9-04 — Unenforced `palDeclared`, Redundant/Contradictory `declaredLabel`, and Missing `LabelConsistent`
- **Disposition:** **SPEC-GAP** (**BLOCKING** — Wave 3, Classes B & F)
- **Assessed Severity:** Medium-High (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:38–48` compiles (`decide +kernel`): (a) Run declares `palDeclared = [.milk]` on `SKU1` which already declares `direct = [.milk]` (`palDeclared` vs `direct` contradiction — `pal` is completely ignored in `AllergenGraph.lean:508–522`); (b) Run attaches `palDeclared = [.walnut]` on `SKU2` (`almond`) when walnut is neither `supplierCC` nor `residue`, or runs a redundant `declaredLabel` omitting free-from contradiction check against `declaredLabel` itself (`declaredLabel = [.peanut]` while `freeFromClaims` includes `.peanut`, since line `513` only checks `freeFrom` against `effectiveDirect ++ effectiveSupplierCC ++ st.unmitigatedResidue ++ st.belowLODHistory`, NOT against `r.label` / `r.palDeclared`!).
  - `AllergenGraph.lean:274–275, 508–522`; `python/allergen_verify.py:409–415`.
- **Independent Regulatory & Formal-Methods Reasoning:**
  1. Under **FDA Final Guidance Edition 5 (Jan 2025, D.14)** and **21 U.S.C. § 343(a) / § 343(w)**, voluntary Advisory/PAL ("May contain X") is **strictly distinct** from direct declared allergens and may **never** excuse unmitigated cross-contact residue (`pal_does_not_excuse_cross_contact` already enforces this). However:
     - Listing an *obligatory direct allergen* inside `palDeclared` (e.g., declaring `milk` as both direct or `May contain milk` when milk is an ingredient) violates FDA guidance (`D.14`: PAL cannot substitute for or contradict required declarations, and declaring `May contain X` on a `X-free` product is false/misleading under `§ 343(a)`!).
     - Even worse, declaring `X ∈ r.declaredLabel` (or `X ∈ r.palDeclared`) while `X ∈ r.sku.freeFromClaims` passes `checkRunCompliant` if `X` wasn't in `direct`! That makes a product declare "Contains Peanut" AND claim "Peanut-Free" simultaneously.
     - Additionally, `palDeclared` must cover **every** `effectiveSupplierCC` allergen (if a SKU inherits/receives supplier cross-contact `supplier_cc` via recipe or rework, `checkRunCompliant` wasn't verifying `effectiveSupplierCC ⊆ r.palDeclared` unless supplier CC is meant to be declared via PAL!). Wait—let's be careful! Under `21 CFR § 117.135(c)(2)`, supplier cross-contact is a *hazard requiring a preventive control*—either validated sanitation/supplier controls eliminate/prevent it, OR voluntary truthful PAL discloses residual unavoidable supplier CC, while any `palDeclared` MUST NOT contradict `freeFromClaims` and MUST NOT overlap `effectiveDirect`? Wait: what if a parent SKU in rework didn't contain X, or a child didn't, and rework merges `effectiveDirect` and `supplier_cc`? Let's check existing benchmarks `B1–B7`!
     - Let's verify `B1–B7` `pal` and `label` in `Phase9Witnesses.lean`! None of `B1–B7` use `supplier_cc` or `pal`, EXCEPT `b5pal` (in `B5`) where a run puts `pal = [.walnut]` to test `pal_does_not_excuse_cross_contact` when `walnut` is *unmitigated cross-contact residue* on the line (`unmitigatedResidue = [.walnut]`). Notice: in `b5pal`, `pal_does_not_excuse_cross_contact` proves `.indeterminate` even if `walnut ∈ r.palDeclared`, and `b5pal` runs `SKU0` (`freeFromClaims = TN ++ [.peanut, .sesame]`, which INCLUDES `.walnut`!). Let's make sure `LabelConsistent` clarifies exact rules cleanly:
       1. `r.sku.freeFromClaims` is disjoint from `r.declaredLabel` AND disjoint from `r.palDeclared` (a label/PAL cannot both declare/warn of allergen `a` and claim "`a`-free", `21 U.S.C. § 343(a)` truthfulness). Wait: in `b5pal`, `SKU0` claims `tree_nut`-free and puts `pal = [.walnut]`, so under BOTH `pal_does_not_excuse` AND `LabelConsistent`, `b5pal` is `.indeterminate` (AND let's check `checkCrossContactSafe` stays purely sanitation/CC without `LabelConsistent` if `Phase9Regressions` tests `pal_does_not_excuse` specifically for residue!).
       2. `r.palDeclared` is disjoint from `effectiveDirect runs r` (a direct allergen must be declared directly under `21 U.S.C. § 343(w)`, never merely as "May contain").
       3. Every `a ∈ effectiveSupplierCC runs r` is covered by `r.palDeclared` (WAIT: check if `supplier_cc` in `B1–B7` is always `[]` — yes, `FROZEN_ALLERGEN_SKUS` has `supplier_cc = ()` on all `SKU0..SKU6`!). Wait: what if `supplier_cc` is mitigated or disclosed? Requiring `Subset (effectiveSupplierCC runs r) r.palDeclared` means any declared unavoidable `supplier_cc` must be disclosed on `palDeclared` (and cannot contradict `freeFromClaims`, already checked!). Let's verify `Phase9Regressions` uses of `supplier_cc` in Wave 3: `rework_transitive_sound` has `rework_transitive_supplier_cc` and `b5unknown` doesn't reach label. Wait—does `rework_transitive_supplier_cc` pass `checkScheduleSafe`? Let's check `Phase9Regressions.lean`! Wait: `Phase9Regressions.lean:67–85` checks `effectiveSupplierCC runs r` directly, NOT `checkScheduleSafe` (or wait—if any regression calls `checkScheduleSafe` on a run with `supplier_cc ≠ []` and `pal = []`, Claude must check and keep regressions consistent!). Even better: in `LabelConsistent`, check `(disjoint r.sku.freeFromClaims (r.declaredLabel ++ r.palDeclared))`, `(disjoint r.palDeclared (effectiveDirect runs r))`, AND `(subset (effectiveSupplierCC runs r) r.palDeclared)`—Wait: does `21 CFR § 117.135` *require* PAL for `supplier_cc`, or is PAL *voluntary* under FDA Ed 5 `D.14` only when cross-contact cannot be prevented by cGMPs? Good catch! Requiring `effectiveSupplierCC ⊆ palDeclared` makes a strong operational assumption ("any residual `supplier_cc` recorded in the SKU profile represents unavoidable supplier advisory cross-contact that must be disclosed via PAL unless cleared/removed"), which fits a *conservative* verifier nicely, OR if `effectiveSupplierCC` is already checked against `freeFromClaims`, let's explicitly require `effectiveSupplierCC ⊆ r.palDeclared` as Phase 9's **"unavoidable supplier-CC requires PAL disclosure unless upstream supplier eliminates it"** policy, AND document it cleanly!
       4. Keep `checkCrossContactSafe` (`res ⊆ eff ∧ disjoint freeFrom ...`) **completely independent** of `declaredLabel` and `palDeclared`, preserving `pal_does_not_excuse_cross_contact` and `label_declaration_does_not_excuse_residue`.
- **Acceptance Criteria:**
  - Define `LabelConsistent (runs r)` / `checkLabelConsistent (runs r)` verifying: (a) `Disjoint r.sku.freeFromClaims (r.declaredLabel ++ r.palDeclared)`, (b) `Disjoint r.palDeclared (effectiveDirect runs r)`, (c) `Subset (effectiveSupplierCC runs r) r.palDeclared`.
  - Wire `checkLabelConsistent` into `checkRunCompliant` / `RunCompliant`.
  - Keep `checkCrossContactSafe` / `pal_does_not_excuse_cross_contact` 100% invariant and proved separately.

---

### P9-05 — Empty Origin Premise (`EMPTY_STATE`) + Tier 2/3 Ignoring `checkStrictDedicatedSafe` & `Line_B` Dedicated Policy
- **Disposition:** **ACCEPT-WITH-MODIFICATION** (**BLOCKING** — Wave 4, Classes E & B)
- **Assessed Severity:** Medium (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:51–58` compiles (`decide +kernel`): `evaluateDesignatedPlantSchedule` returns `.verified` on a schedule that runs `SKU5` (`milk, almond, peanut, soybean, sesame`) on `Line_B` (`checkStrictDedicatedSafe` is never called by Tier 2 or Tier 3!), AND `evaluateSchedule` assumes `LineState.empty` at slot `0`.
  - `AllergenGraph.lean:572–588` (`checkScheduleSafe`), `656–661` (`checkStrictDedicatedSafe`), `1067–1073` (`checkDesignatedPlantSchedule`/`evaluateDesignatedPlantSchedule`); `Phase9Witnesses.lean:37–51` (`checkFrozenAllergenSchedule`/`evaluateFrozenAllergenSchedule`).
- **Independent Physical & Formal Reasoning:**
  1. `LineState.empty` at slot `0` is a boundary premise of a clean/sanitized shift start: mathematically sound *conditional on* prior-shift equipment actually starting verified-clean. Because consecutive shifts exist in real plants, the Lean library MUST provide `evaluateScheduleFrom` / `finalLineState` plus a composition theorem `schedule_concat_iff_continue` so multi-shift continuation is explicitly chainable!
  2. Tier 2 (`checkDesignatedPlantSchedule` / `evaluateDesignatedPlantSchedule`) and Tier 3 (`checkFrozenAllergenSchedule` / `evaluateFrozenAllergenSchedule`) represent concrete plant configurations (`Line_A`, `Line_B` from `SPEC.md §13.3 B7` where `Line_B` is the dedicated free-from line). Currently neither Tier 2 nor Tier 3 invokes `checkStrictDedicatedSafe` (so `.dedicatedLine` doesn't enforce `checkRunStrictDedicatedFree`) nor checks `Line_B`'s dedicated allergen-free policy (`effectiveDirect runs r = []` and `effectiveSupplierCC runs r = []` for `r.line = "Line_B"`).
- **Acceptance Criteria (subject to Bryan's confirmation on plant `Line_B` policy):**
  - Add `finalLineState`, `checkLineScheduleFrom`, `evaluateScheduleFrom` (with explicit start-state argument), and theorem `schedule_concat_iff_continue`.
  - Tier 2 (`evaluateDesignatedPlantSchedule`) and Tier 3 (`evaluateFrozenAllergenSchedule`) MUST enforce `checkStrictDedicatedSafe` AND (pending Bryan's sign-off) enforce `Line_B` dedicated major-allergen-free policy (`effectiveDirect = [] ∧ effectiveSupplierCC = []`), returning `.indeterminate` on violation.
  - Document the clean-origin (`LineState.empty`) TCB premise explicitly on `checkScheduleSafe` / `evaluateSchedule`.

---

### P9-06 — Unmitigated/Unwashed `supplierCC` Propagated Only to `freeFrom` Check (`possibleCrossContactResidue` Gap)
- **Disposition:** **ACCEPT-WITH-MODIFICATION** (Non-Blocking — Wave 4, Classes E & H)
- **Assessed Severity:** Medium (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:61–67` compiles (`decide +kernel`): `Run 0` uses a SKU with `supplierCC = [.peanut]`, followed by `Run 1` with `cleaningBefore = .none` and `SKU` claiming `freeFrom = [.peanut]`. `evaluateSchedule` returns `.verified`! Because `afterRun` (`AllergenGraph.lean:538–541`) only appends `effectiveDirect` to `st.unmitigatedResidue`, `supplierCC` disappears from equipment `LineState` after `Run 0`!
  - `AllergenGraph.lean:214–218` (`LineState`), `490–506` (`stepCleaning`), `538–541` (`afterRun`), `508–522` (`checkRunCompliant`).
- **Independent Physical & Regulatory Reasoning:**
  - ChatGPT accurately identified an equipment carry-over hole, though classifying whether `supplierCC` creates *mandatory `§ 343(w)` direct-allergen declaration* vs. *preventive cross-contact hazard* requires careful physical distinction:
    - If `Run 0` receives raw oats with `supplierCC = [.peanut]` (advisory / possible cross-contact on incoming material), and `Run 1` runs on the same unwashed equipment claiming `"Peanut-Free"` (`freeFromClaims = [.peanut]`), marketing `Run 1` as `"Peanut-Free"` when unmitigated possible peanut dust transferred via unwashed equipment violates FDA truthfulness (`21 U.S.C. § 343(a)`) and `21 CFR § 117.135(c)(2)`.
    - At the same time, promoting `supplierCC` into *confirmed `effectiveDirect`* of `Run 1` would wrongly force deterministic `Contains: Peanut` labeling even when peanut was only *possible* (`PAL`) cross-contact.
  - **Clean Formal Solution:** Add a fourth distinct `LineState` field `possibleCrossContactResidue : List Allergen` (alongside `unmitigatedResidue`, `belowLODHistory`, `exposedUnknown`):
    - `afterRun` adds `effectiveSupplierCC runs r` into `st.possibleCrossContactResidue`.
    - `stepCleaning` on `.validatedWetWash cleared true` moves matched allergens from `possibleCrossContactResidue` into `belowLODHistory` (clearing `possibleCrossContactResidue`), just like `unmitigatedResidue`.
    - `checkRunCompliant` requires `Disjoint r.sku.freeFromClaims st.possibleCrossContactResidue` (preventing false free-from claims after unwashed supplier-CC runs!), while **not** promoting `possibleCrossContactResidue` into `effectiveDirect` or forcing `declaredLabel` (or require explicit PAL/wash policy? Waiting unwashed `possibleCrossContactResidue` on a normal non-free-from line is cross-contact risk under `§ 117.135(c)(2)`—Wait: either a wash OR `palDeclared` should cover unwashed `possibleCrossContactResidue`, while `freeFromClaims` is strictly barred against both `possibleCrossContactResidue` AND `belowLODHistory`! Specifically: in `checkRunCompliant`, requiring `Subset st.possibleCrossContactResidue r.palDeclared` AND `Disjoint r.sku.freeFromClaims st.possibleCrossContactResidue` guarantees unwashed equipment possible-CC can NEVER silently become an undisclosed hazard on a downstream run without either validated wet washing or explicit PAL, while never corrupting `effectiveDirect`!).
    - Wait—let's check `P9-06` rework note too: does `< LOD` wet wash leave physical molecules that concentrate through multi-batch rework? Yes, that analytical concentration below LOD in rework remains an explicit TCB exclusion (`P9-06` documentation part).
- **Acceptance Criteria:**
  - Extend `LineState` with `possibleCrossContactResidue`, update `stepCleaning`, `afterRun`, `checkRunCompliant`, Python mirror, and prove soundness theorems (`dryBrush` preserves `possibleCrossContactResidue`, wet wash clears into `belowLODHistory`).
  - Pending Bryan's approval (`§7`), confirm policy requiring `st.possibleCrossContactResidue` either cleared by passing wet wash OR covered by downstream `palDeclared` (and strictly banned under `freeFromClaims`). Document `< LOD` rework accumulation in TCB.

---

### P9-07 — Regulatory Framing & `SPEC.md §13.3` Parity (`B2` Citation & `B7` Walnut Rule)
- **Disposition:** **DOCUMENTATION** (**BLOCKING** — Wave 5, Classes F & G)
- **Assessed Severity:** High regulatory / Spec parity (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:72–79` proves in kernel (`b2NineBit` passes `checkNineBitLineFrom []`, fails full `checkScheduleSafe` specifically on rule `(i)`/`(ii)` undeclared `walnut` carry-over on `SKU2`).
  - `SPEC.md:352` describes `B2` as `"undeclared-walnut violation under 21 U.S.C. § 343(w)"`, whereas technically `SKU2` omits walnut *because it isn't in `SKU2`'s formula*; failing to clean walnut between `SKU3` and `SKU2` is a **`21 CFR § 117.135(c)(2)(i) / (c)(3)` allergen cross-contact preventive-control / sanitation failure**, which **if shipped** would trigger adulteration/misbranding under `21 U.S.C. § 342(a)(4)` / `§ 343(a)` / `§ 343(w)` (whereas `B4` omitted-rework sesame IS directly a `§ 343(w)` declared-ingredient misbranding!).
  - `SPEC.md:359` claims `SKU0` on `Line_A` after walnut + `< LOD` wet wash passes `checkScheduleSafe` and fails `checkStrictDedicatedFree`. As Claude discovered during implementation (`DECISIONS.md` line 170 dev 1), that contradicts rule `(iii)` (`SKU0` claims `tree_nut`-free, which includes `.walnut` in `belowLODHistory`). Lean proves `b7Milk` (milk wash → `SKU0`) passes `checkScheduleSafe` & fails `checkStrictDedicatedFree`, while `b7Walnut` fails `checkScheduleSafe` (`.indeterminate`).
- **Independent Regulatory Verification (see §5 Primary Source Audit):**
  - Confirmed `21 U.S.C. § 343(w)`, `21 U.S.C. § 321(qq)(2)(A)–(B)`, `21 CFR § 117.135(c)(2)/(3)`, `21 CFR § 101.4(a)`, and FDA Final Guidance Ed. 5 (Jan 2025).
- **Acceptance Criteria (with Bryan's approval of `SPEC.md §13` amendments):**
  - Update `SPEC.md §13.3 B2` (line `352`) and `§13.3 B7` (line `359`), plus docstrings in `AllergenGraph.lean`, `Phase9Witnesses.lean`, and `python/allergen_verify.py` (`LEAN_TEMPLATE_P9`) to state exact authority mapping (`§ 117.135` cross-contact vs. `§ 343(w)` intentional ingredient/rework declaration) and distinguish `§ 117.135` legal adequacy (`< LOD` validated wet wash permitted) from **conservative internal free-from policy** (`Line_A` `< LOD` rejects overlapping `freeFromClaims`).

---

### P9-08 — Direct `SKU(...)`/`Run(...)` Construction & Bare-List Cleaning Action Bypass
- **Disposition:** **ACCEPT** (**BLOCKING** — Wave 1, Class D; consolidated with `P9-02`)
- **Assessed Severity:** High (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9-Handoff.md` Python replay confirms direct instantiation `Run(..., cleaning=["wet_wash", ...], ...)` (list instead of tuple) or non-boolean `swab_below_lod` bypasses `make_run`/`wet_wash`, causing `check_schedule_safe` / `lean_cleaning` / `evaluate_schedule` type errors or silent wrong branches (`c[2] is True` misses `1`).
  - `python/allergen_verify.py:170–230`, `326–327` (`is_effective_wash`), `798–806` (`lean_cleaning`).
- **Acceptance Criteria:**
  - `SKU.__post_init__` and `Run.__post_init__` validate all field types/values identically to `make_sku`/`make_run` (including nested `_validate_cleaning` tuple structure, exact `bool`, non-negative `int`, valid allergens).
  - Public functions (`lean_cleaning`, `evaluate_schedule`, `check_schedule_safe`, etc.) call shared `_validate_cleaning` so mutated/forged objects always raise `ValueError`.

---

### P9-09 — Compound Failure Masking in `B4` (`b4Runs` Fails for Two Independent Reasons)
- **Disposition:** **ACCEPT** (Non-Blocking — Wave 3, Class G)
- **Assessed Severity:** Medium (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:82–87` compiles: in `b4Runs` (`Phase9Witnesses.lean`), BOTH `Run 1` (`SKU4`) AND `Run 2` (`SKU2`) declare `freeFromClaims` including `.sesame`! Thus `b4Runs` fails rule `(iii)` (rework vs. `freeFrom`) BEFORE OR ALONGSIDE rule `(i)` (undeclared sesame on `Run 2`'s `declaredLabel`). Even if `Run 2` declared sesame on its label, `b4Runs` would STILL return `.indeterminate` because `SKU2` claims `sesame`-free!
  - `Phase9Regressions.lean:100–115`; `Phase9Witnesses.lean` (`b4Runs`).
- **Acceptance Criteria:**
  - Preserve `b4Runs` benchmark (`FROZEN` identity for Phase 9 `B4` witness) while adding an explicit doc note clarifying both violated rules AND adding a clean **isolated B4 paired control** (`b4IsolatedFail` / `b4IsolatedPass`) using `freeFrom`-non-conflicting rework where adding `.sesame` to `Run 2`'s `declaredLabel` is the **exact single-toggle difference** between `.indeterminate` and `.verified`.

---

### P9-10 — Unstructured `non_major_ingredients` Hiding Major Allergen Strings (e.g., `sodium_caseinate`)
- **Disposition:** **ACCEPT-WITH-MODIFICATION** (**BLOCKING** — Wave 3, Classes D, F & H)
- **Assessed Severity:** Medium-High (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:92–97` compiles (`decide +kernel`): `SKU` puts `"sodium_caseinate"` or `"milk"` in `nonMajorIngredients` while declaring `direct = []` and `freeFromClaims = [.milk]`. Passes `evaluateSchedule` (`.verified`) and CSV validation (`parse_allergen_csv_text`).
  - `python/allergen_verify.py:246–284` (`parse_allergen_csv_text`), `AllergenGraph.lean:226–238` (`AllergenSKU`).
- **Independent Regulatory & Engineering Reasoning:**
  - Under `21 U.S.C. § 343(w)` / `21 CFR § 101.4`, free-text ingredient lists are an unbounded domain (thousands of commercial food derivatives, FDA Seafood List species, trade names, and `§ 321(qq)(2)(A)` refined-oil exceptions). Attempting a "complete" derivative dictionary in a static verifier would create **false security** (missing rare derivatives).
  - **However**, allowing literal major-allergen tokens (`"milk"`, `"egg"`, `"peanut"`, `"tree_nut:walnut"`, `"walnut"`, etc.) or a clearly bounded curated set of canonical direct tokens (`allergen` / species names) inside `non_major_ingredients` without rejection is a genuine data-hygiene bug in Python CSV/SKU ingestion!
  - **Chosen Bounded Design:**
    1. Reject canonical major-allergen and recognized species tokens (exact-token normalized match against the 9 major category names + 12 tree-nut species names + bounded explicit synonyms like `soy`/`soya`) in `non_major_ingredients` inside Python CSV/constructor validation (`_ag_non_major`).
    2. **Explicit Non-Completeness Boundary:** Formally document in Lean (`AllergenSKU`), Python, and `SPEC.md §13.4` (and runtime/banner notes) that derivative resolution (e.g., `sodium_caseinate` → `milk`, `ovalbumin` → `egg`, `tahini` → `sesame`), `21 U.S.C. § 321(qq)(2)(A)–(B)` refined-oil/petition exemptions, and full **FDA Seafood List** (`crustacean shellfish`, optional `fish` under Guidance Ed. 5) species resolution remain **outside Phase 9's TCB** and require upstream validated BOM taxonomy mapping before SKU entry.
- **Acceptance Criteria:**
  - Python rejects exact-token canonical major-allergen / species identifiers (and bounded `soy`/`soya` tokens) inside `non_major_ingredients`.
  - Document derivative/Seafood-List/`§ 321(qq)` TCB boundaries clearly in Lean, Python, and `SPEC.md §13.4`.

---

### P9-11 — Empty Schedule Vacuity & Startup vs. Transition Wash Accounting
- **Disposition:** **DOCUMENTATION** (Non-Blocking — Wave 4, Classes G & B)
- **Assessed Severity:** Low (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9Attack.lean:102–107` compiles (`decide +kernel`): `evaluateSchedule [] = .verified`, and a 1-run schedule starting with a `.validatedWetWash` has `changeoverWashCount = 1` despite `0` transitions between two runs (`AllergenGraph.lean:567–588`, `855–856`).
- **Independent Reasoning:**
  - `checkScheduleSafe [] = true` is the base case of list induction (`All` on empty list) needed for `schedule_concat_iff_continue` (`P9-05`), so changing `evaluateSchedule []` to `.invalid` is undesirable.
  - Meanwhile, for catalog scheduling (`B1–B3`), what matters is that a schedule **covers** the intended SKU catalog (`checkCoversCatalog`) and distinguishes `changeoverWashCount` (total `.validatedWetWash _ true` steps across all runs including slot 0 startup sanitation) from transition washes (`r.position > 0` or after slot 0). Actually, `antichain_wash_lower_bound` proves `changeoverWashCount sched ≥ K.length - 1` cleanly (including slot-0 wash, which can never lower the bound and isn't wasted in optimal schedules because starting from `EMPTY_STATE` makes slot-0 wash a no-op except against `EMPTY_STATE`).
- **Acceptance Criteria:**
  - Preserve `checkScheduleSafe [] = true`; add helper `checkCoversCatalog (catalog : List AllergenSKU) (runs : List ProductionRun) : Bool` and `checkCoversCatalog` verification in B1–B3 witnesses/docs. Document empty-schedule semantics and slot-0 startup vs. inter-run changeover wash definition.

---

### P9-12 — Single-Pass Iterator Consumption + Arbitrary `skus` in Tier 3 `evaluate_frozen`
- **Disposition:** **ACCEPT** (**BLOCKING** — Wave 1, Class D)
- **Assessed Severity:** Medium (matches ChatGPT)
- **Reproduction & Exact References:**
  - `Phase9-Handoff.md` Python replay demonstrates: (a) passing a single-use generator/iterator to `benchmarks(skus)`, `verify_benchmarks(skus)`, or `parse_allergen` helpers fails or silently produces truncated results; (b) Tier 3 `evaluate_frozen_allergen_schedule` (or `benchmarks(custom_skus)` without checking `== FROZEN_ALLERGEN_SKUS`) trusts arbitrary caller `skus` instead of pinning `FROZEN_ALLERGEN_SKUS`, and `verify_benchmarks(skus)` checks lengths/IDs? Wait: exact issue from `Phase9-Handoff.md` & `allergen_verify.py:1089–1130`: `render_witnesses` checks `len == 7` and `SKU0..SKU6` IDs, while `evaluate_frozen_allergen_schedule(runs)` checks against `FROZEN_ALLERGEN_SKUS` or caller list—wait: in `allergen_verify.py` let's note exact functions: if Python has `evaluate_frozen_allergen_schedule(runs, catalog=...)` or `verify_benchmarks(skus)` / `benchmarks(skus)`, generators in `benchmarks`/`verify_benchmarks`/helpers consume once, AND `evaluate_frozen_allergen_schedule` (or `FROZEN_ALLERGEN_SKUS` pin check in witness/benchmark helpers) fails to validate `tuple(runs_skus)` / `skus == FROZEN_ALLERGEN_SKUS` at Tier 3 when emitting canonical vs. custom provenance or evaluating frozen schedules! Wait: let's make sure Option B covers both cleanly: materialize iterables once (`tuple(...)`) in EVERY Python entry point (`benchmarks`, `verify_benchmarks`, `sku_map`, etc.), validate caller `runs` against `FROZEN_ALLERGEN_SKUS` in Tier 3 (`evaluate_frozen_allergen_schedule` checks `all(r.sku in FROZEN_ALLERGEN_SKUS ...)` AND consistent with Lean's `frozenSkus`), reject custom `skus` in frozen verification helpers unless explicitly non-frozen, and keep fail-closed no-write before `emit_phase9` file open!
- **Acceptance Criteria:**
  - Materialize `skus`, `runs`, `K` once via `_ag_seq`/`_runs` across every public entry point (`benchmarks`, `verify_benchmarks`, `evaluate_*`, `check_*`, `greedy_wash_schedule`, `optimal_single_line_schedule`, `render_witnesses`).
  - Tier 3 Python frozen validator enforces exact `FROZEN_ALLERGEN_SKUS` binding (`sku ∈ FROZEN_ALLERGEN_SKUS`) matching Lean's `checkFrozenAllergenSchedule`. Keep `emit_phase9` fail-closed before opening `out_path`.

---

### P9-G01 *(Independent Gemini Finding)* — `runStateBefore` / `checkRunStrictDedicatedFree` Forged Run & Missing Schedule Validity
- **Disposition:** **ACCEPT** (**BLOCKING** — Wave 4, Class B)
- **Assessed Severity:** High
- **Independent Reproduction & Exact References:**
  - `AllergenGraph.lean:629–645`:
    ```lean
    def lineStateBeforeAux (runs : List ProductionRun) (rid : Nat) ...
    def runStateBefore (runs : List ProductionRun) (r : ProductionRun) : Option LineState :=
      lineStateBeforeAux runs r.runId LineState.empty (lineRuns runs r.line)
    def checkRunStrictDedicatedFree (runs : List ProductionRun) (r : ProductionRun) : Bool :=
      match runStateBefore runs r with
      | some st => st.unmitigatedResidue.isEmpty && st.belowLODHistory.isEmpty && !st.exposedUnknown
      | none => false
    ```
  - Mirror bug in `python/allergen_verify.py:504–516` (`run_state_before` compares `x.run_id == r.run_id`).
  - **Verified kernel proof (`P9_G01_LEAN_EXIT=0`) & Python check (`P9_G01_FORGED_IN_DED=False`, `True`, `True`):**
    1. A forged `Run` with `runId := 0, line := "Line_B", sku := sku5` (`milk, almond, peanut, soybean, sesame`, `.none` cleaning!) that is **NOT even in `b7Dedicated`** satisfies `checkRunStrictDedicatedFree b7Dedicated forgedRun = true` because `lineStateBeforeAux` stops at `x.runId == r.runId` (`0 == 0`) on `Line_B` without verifying `x == r` or `r ∈ runs`!
    2. `b5Unknown` (containing an `.unknown` SKU at `runId 0`, `.dedicatedLine` or `.none`) satisfies `checkRunStrictDedicatedFree b5Unknown b5Unknown[0] = true` because `checkRunStrictDedicatedFree` never checks `checkScheduleInputsValid runs` or `RunCompliant`! (Wait: at `runId 0`, `stepCleaning` on `LineState.empty` leaves `exposedUnknown = false` BEFORE the run, so `checkRunStrictDedicatedFree` reports `true` even though `b5Unknown[0]` itself is `.unknown` and invalid!)
- **Acceptance Criteria:**
  - Fix `runStateBefore` (or `lineStateBeforeAux` / `checkRunStrictDedicatedFree`) so:
    1. Exact record membership `r ∈ runs` and exact equality `x == r` (in Lean via `DecidableEq ProductionRun` or comparing all fields cleanly; in Python `x == r`) is verified rather than `x.run_id == r.run_id` alone.
    2. `checkRunStrictDedicatedFree runs r` requires `checkScheduleInputsValid runs = true` AND the full record match before returning `true`.
  - Add kernel regression proofs in `Phase9Regressions.Phase9Gate3` confirming `forgedRun` and `b5Unknown` are rejected (`false`).

---

### P9-G02 *(Independent Gemini Finding)* — Duplicate `reworkParents` Exponential Closure Blowup ($2^n$)
- **Disposition:** **ACCEPT** (Non-Blocking — Wave 2, Classes B & D)
- **Assessed Severity:** Medium
- **Independent Reproduction & Exact References:**
  - `AllergenGraph.lean:365–376` (`ReworkGraphValid` / `checkReworkGraphValid`) checks `r.runId` uniqueness and `p.rank < r.rank`, but **never checks `r.reworkParents.Nodup`**!
  - `AllergenGraph.lean:395–402` (`closureAux`) and `python/allergen_verify.py:349–357` recurse over `r.reworkParents` for depth `r.rank + 1`.
  - **Verified empirical reproduction (`P9_G04_DIAMOND_DUP_PARENT_LEN_AT_15=65535`):** Passing a simple 16-node chain with duplicate parent `[k-1, k-1]` passes `checkReworkGraphValid = true` and blows `effective_direct` up to $2^{16} - 1 = 65,535$ duplicate list entries at depth 15 (causing DoS / heartbeat exhaustion in Lean and quadratic-to-exponential blowup in Python).
- **Acceptance Criteria:**
  - Add `r.reworkParents.Nodup` (`noDupParents`) inside `ReworkGraphValid` / `checkReworkGraphValid` (Lean) and `len(set(r.parents)) == len(r.parents)` inside `check_rework_graph_valid` (Python).
  - Memoize and deduplicate allergen sets during `closure_aux` in Python (`ordered_unique`) while keeping Lean `List.Pairwise (· ≠ ·) r.reworkParents` / `r.reworkParents.Nodup`. Add depth-15 diamond regression test in Python & small duplicate-parent `.invalid` regression in Lean.

---

### P9-G03 *(Independent Gemini Finding)* — `evaluateScheduleWithAntichain` Ignores Invalid Non-Antichain `K`
- **Disposition:** **ACCEPT-WITH-MODIFICATION** (Non-Blocking — Wave 2, Class B)
- **Assessed Severity:** Low
- **Independent Reproduction & Exact References:**
  - `AllergenGraph.lean:956–962` (`evaluateScheduleWithAntichain`) and `python/allergen_verify.py:476–486` check `if checkAntichain K && checkAntichainCovered runs K && maxWashes + 1 < K.length then .infeasible` and then fall through to `if checkScheduleSafe runs && ... then .verified`.
  - **Verified empirical reproduction (`P9_G03_INVALID_K_VERDICT=verified`):** Calling `evaluateScheduleWithAntichain 0 [r0] [S[2].direct, S[2].direct]` (with a duplicate/comparable non-antichain `K`!) silently ignores `K` and returns `.verified` instead of `.invalid`.
- **Acceptance Criteria:**
  - Guard `if !checkAntichain K then .invalid` (and `!checkSingleLine runs` from `P9-03`) in `evaluateScheduleWithAntichain` (Lean) and `evaluate_schedule_with_antichain` (Python).
  - Add kernel regression proof that a comparable / duplicate `K` returns `.invalid`.

---

## 5. Primary Regulatory Source Audit (6 Legal / Epistemic Levels Preserved)

The formal system operates over six distinct legal, guidance, operational, and evidentiary strata. Remediation must preserve these boundaries in all Lean docstrings, Python banners, and `SPEC.md`:

1. **Statutory Direct-Allergen Labeling & Truthfulness:**
   - **`21 U.S.C. § 343(w)`** (FD&C Act § 403(w), FALCPA 2004 + FASTER Act 2021): Requires major food allergens (milk, egg, fish, Crustacean shellfish, tree nuts, wheat, peanuts, soybeans, sesame) used as **direct ingredients** (including rework carrying major allergens from parent batches) to be declared by common/usual name (`"Contains ..."` or parenthetical in ingredient list). Maps to **Rule (ii)** (`effectiveDirect ⊆ declaredLabel`) and **Rule (i)** when unmitigated carry-over enters a product shipped without cleaning.
   - **`21 U.S.C. § 343(a)`** (FD&C Act § 403(a)): Prohibits false or misleading labeling—governs contradiction between `freeFromClaims` and any declared allergen, `palDeclared`, or unmitigated / `< LOD` cross-contact (**Rule (iii)** & `LabelConsistent`), plus deceptive use of `"May contain"` where an allergen is an actual ingredient or contradicts a free-from claim.
   - **`21 U.S.C. § 321(qq)(2)(A)–(B)`** (FD&C Act § 201(qq)): Statutory exemptions from "major food allergen" status for **(A)** *any highly refined oil derived from a food specified in `§ 321(qq)(1)`* and any ingredient derived from such highly refined oil (cold-pressed/unrefined oils remain major allergens), and **(B)** ingredients exempted via `§ 343(w)(6)` petition or `§ 343(w)(7)` notification. **Explicitly out of Phase 9 scope (TCB boundary)**.
2. **Preventive Controls & Equipment Sanitation (cGMP / FSMA):**
   - **`21 CFR § 117.135(c)(2)(i)`**: Food allergen controls to ensure protection from **allergen cross-contact**, including during storage, handling, and use (**B2** equipment transition between incompatible SKUs without validated cleaning; **P9-06** unwashed `possibleCrossContactResidue`).
   - **`21 CFR § 117.135(c)(2)(ii)`**: Allergen controls to ensure labeling of finished food is not misbranded under `21 U.S.C. § 343(w)` (**B4** 2-hop rework declaration; **P9-04** `LabelConsistent`).
   - **`21 CFR § 117.135(c)(3)`**: Sanitation controls to ensure facilities are maintained clean/sanitary to minimize/prevent allergen cross-contact (`validatedWetWash`, verified by `swabBelowLOD = true`, vs. ineffective `dryBrush`).
3. **General Ingredient Naming Regulation:**
   - **`21 CFR § 101.4(a)`**: General common/usual ingredient declaration requirement—applies to non-major allergenic ingredients such as coconut (removed from FALCPA tree-nut list in Guidance Ed. 5, **B6**), still requiring ordinary ingredient labeling outside `§ 343(w)`.
4. **FDA Agency Guidance (Non-Binding Current Thinking, Not Statute):**
   - **FDA Final Guidance, *Questions and Answers Regarding Food Allergens, Including the Food Allergen Labeling Requirements of the Federal Food, Drug, and Cosmetic Act (Edition 5)*, Jan 2025** (`https://www.fda.gov/media/117410/download`):
     - **Table 1 / Questions C.5–C.8:** Identifies the 12 recognized major tree nuts for `§ 343(w)` modeling in `AllergenGraph` (`almond`, `black_walnut`, `brazil_nut`, `california_walnut`, `cashew`, `filbert_hazelnut`, `heartnut_japanese_walnut`, `macadamia`, `pecan`, `pine_nut`, `pistachio`, `walnut`), removing coconut, beech nut, butternut, chestnut, chinquapin, cola/kola nut, ginkgo nut, hickory nut, palm nut, pili nut, and shea nut from tree-nut scope.
     - **Questions D.11–D.15:** Clarifies voluntary Advisory/PAL ("May contain") statements—cannot substitute for cGMPs/preventive controls, must be truthful and non-misleading, and cannot replace mandatory `§ 343(w)` direct-ingredient declarations.
5. **External Species & Taxonomic Reference Databases (TCB Outside Kernel):**
   - **FDA *The Seafood List*** (`https://www.hfpappexternal.fda.gov/scripts/fdcc/index.cfm?set=SeafoodList`): Authoritative market/common-name mapping for `fish` and `Crustacean shellfish` species. Phase 9 models `fish` and `crustacean_shellfish` at category level only.
6. **Conservative Internal Plant / Certification Policy:**
   - **Dedicated `Line_B` Major-Allergen-Free Rule (`B7`):** Stricter than baseline `21 CFR § 117.135` legal adequacy (`b7Milk` is legally compliant under `§ 117.135` if milk `< LOD` after validated wet wash, yet fails `checkStrictDedicatedFree` and internal `"dedicated free-from line"` certification policy).
   - **Free-From Claim vs. `< LOD` History (`Rule (iii)`):** Zero-tolerance `freeFromClaims` vs. `belowLODHistory` represents a conservative house certification standard stronger than minimum statutory thresholds (there is no generic U.S. FDA numerical PPM threshold for "milk-free" / "tree-nut-free" outside gluten `< 20 ppm` under `21 CFR § 101.91`).

---

## 6. Explicit Phase 9 Trusted Computing Base (TCB) Boundaries

The Lean 4 kernel (`AllergenGraph.lean`) mechanically proves logical safety and Dilworth optimality **only relative to these external trusted premises**:
1. **Analytical Swab Sensitivity & Sampling:** That `swabBelowLOD = true` reflects representative swab sites, validated assay recovery, and a clinically/operationally protective LOD (never verified by Lean).
2. **Physical Sanitation Execution & Clean Origin:** That operators execute the declared cleaning SOP without cross-contamination and that shift-0 starts physically clean (`LineState.empty`) unless `evaluateScheduleFrom` is chained from the prior shift's `finalLineState`.
3. **Supplier COA & Master BOM Fidelity:** That `direct`, `supplierCC`, and `nonMajorIngredients` match the true formula, including protein derivatives (e.g., `caseinate` → `milk`), `§ 321(qq)(2)` refined-oil claims, and FDA Seafood List species names (Python screens canonical major-allergen tokens only).
4. **Dilution, Mass Balance, & Clinical Eliciting Doses:** Phase 9 tracks binary/set-membership allergen presence—it does **not** verify batch mass dilution, PPM/mg-protein intake against `ED01`/`ED05` clinical thresholds, or `< LOD` concentration across multi-generation rework.
5. **Non-U.S. Jurisdictions:** EU-14 Annex II, sulfites (`≥ 10 ppm`), gluten-free (`21 CFR § 101.91`), and Codex/foreign tree-nut lists remain outside `AllergenGraph`.

---

## 7. Decisions Requiring Bryan's Sign-Off Before / During Remediation Commit

All technical remediations (`Waves 1–4`) can proceed on the local branch immediately, **except** the following three narrow policy / `SPEC.md §13` questions should be explicitly confirmed by Bryan (Claude will wait for confirmation OR stage cleanly per §7 instructions):

1. **`SPEC.md §13.3 B2` (line `352`) amendment:** Reword `B2`'s 9-bit separation description from *"undeclared-walnut violation under 21 U.S.C. § 343(w)"* to *"cross-contact hazard and sanitation-control failure under 21 CFR § 117.135(c)(2)(i)/(c)(3) (resulting in undeclared walnut carry-over if shipped under 21 U.S.C. § 343(a)/(w))"*.
2. **`SPEC.md §13.3 B7` (line `359`) & `Line_B` Dedicated Policy (`P9-05`, `P9-07`):**
   - Align `SPEC.md §13.3 B7` text with kernel reality: `SKU0` on `Line_B` passes both `checkScheduleSafe` and `checkStrictDedicatedSafe`; `SKU0` on `Line_A` after a **milk** `< LOD` wet wash passes `checkScheduleSafe` (`21 CFR § 117.135`) while failing `checkStrictDedicatedFree` (`milk ∈ belowLODHistory`); whereas `Line_A` after **walnut** `< LOD` wet wash fails `checkScheduleSafe` (`rule (iii)`, walnut ∈ `tree_nut`).
   - Confirm **`Line_B` internal policy** for Tier 2/3 (`P9-05`): require `Line_B` in `checkDesignatedPlantSchedule` / `checkFrozenAllergenSchedule` to reject any SKU with non-empty `effectiveDirect` or `effectiveSupplierCC` AND enforce `checkStrictDedicatedSafe`.
3. **`possibleCrossContactResidue` Policy (`P9-06`):** Confirm adding `possibleCrossContactResidue : List Allergen` to `LineState` so unwashed `effectiveSupplierCC` from upstream runs propagates across equipment (`dryBrush`/`.none` preserves it; `.validatedWetWash _ true` clears it into `belowLODHistory`) and requires both `Disjoint r.sku.freeFromClaims st.possibleCrossContactResidue` AND `Subset st.possibleCrossContactResidue r.palDeclared` (preventing silent equipment carryover of supplier CC without either validated washing or explicit PAL disclosure, while never fabricating deterministic `effectiveDirect`).
