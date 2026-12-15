# Phase 8 Gate 3: Independent Adjudication & Scientific/Regulatory Review

**Date:** 2026-12-15
**Reviewer:** Gemini (Independent Mathematical Auditor, Humanitarian-Nutrition Reviewer, Food-Safety Regulatory Analyst & Integration Lead)
**Audited Commit:** `a051b0e20f18931f1b8a35ae89299fb0b40167cd` (`Phase 8 Gate 3: audit ration certificates, depot margins and nutrition assumptions`)
**Parent Baseline:** `f4ba6f2959cc8811ea4478e84d724b376ebf088d` (`SPEC.md §11` freeze at `1caf47d`)
**Artifacts Reviewed:** `audits/phase-8/Phase8-Handoff.md`, `audits/phase-8/Phase8Attack.lean`, `SPEC.md §11`, `data/biosecurity_ration_stocks.csv`, `RobustFormulation/BiosecurityRation.lean`, `RobustFormulation/Phase8Witnesses.lean`, `RobustFormulation/Phase8Regressions.lean`, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`

---

## 1. Executive Assessment

- **Mathematical Kernel Integrity (SOUND):** Zero false theorems, zero Lean unsoundness bugs, zero `sorryAx`/`ofReduceBool`/`native_decide`, and zero compromised LP/Farkas/PoR/depot proofs were found. Every exact rational witness in `Phase8Witnesses.lean` checks under Lean `v4.36.0` with standard axioms (`[propext, Classical.choice, Quot.sound]`).
- **Why Phase 8 Must Remain OPEN Pending Gate 3 Remediation:** ChatGPT's Gate 3 audit exposed three genuine high-severity defects across **scientific specification alignment** (`P8-01`, `P8-02a`, `P8-03`) and **Python LP input integrity** (`P8-04` + independent Gemini discovery `P8-G01`), alongside medium/low API, identity, and operational-margin hardening items (`P8-05`–`P8-12`):
  1. **Sphere Handbook 2018 Vitamin A Mismatch (`P8-01`):** `SPEC.md §11` cited **Sphere Handbook (2018)** for `500 µg RAE` Vitamin A, whereas **Sphere 2018 Appendix 6 (p. 260)** specifies **`550 µg` Vitamin A** (`500 µg` was the older Sphere 2011 / WHO 2000 value). The existing depot sheet's worst corner delivers `25509/50 = 510.18 µg/day`, falling `39.82 µg` short (`evaluateBioDepotBatch` flips `.verified -> .indeterminate` on Row `6`). Following Option C, we preserve all 12 historical `500 µg` benchmarks explicitly relabeled as a `historical 500 µg / Sphere 2011 house profile` AND add a separately designated `sphere2018BioLimits` (`550 µg`) benchmark suite.
  2. **Asymmetric Conservatism of `0 kcal/g` Fiber (`P8-02a`):** Treating dietary fiber as `0 kcal/g` lowers `kcal`, which is **conservative** for the `≥ 2,100 kcal` floor (Row `2`) but **anti-conservative** for minimum macronutrient energy shares (`≥ 10%` protein, `≥ 17%` fat; Rows `3–4`). At `corner 0` on an admissible COA lot (`Phase8Attack.lean:31-53`), adding `2 kcal/g` (`8 kJ/g`, FAO Food and Nutrition Paper 77) adds `63.5076 kcal` of fiber energy and drops protein share to `≈ 9.73% < 10%`.
  3. **Toxicological Reference Scope (`P8-03`):** JECFA 72nd (2010) established a **group PMTDI** (`1 µg/kg bw/day`) covering **DON + `3-Ac-DON` + `15-Ac-DON`** (excluding `DON-3-glucoside`), whereas Phase 8 Row `8` tracks **parent DON only** for a single `60 kg` reference adult with zero background-diet allowance. Similarly, FDA's `1 ppm` DON advisory applies specifically to finished wheat products (`wheat_flour`), while applying `1,000 ppb` across non-wheat stocks is project screening policy.
  4. **Python Iterator Consumption & Short-Tuple Risks (`P8-04` + `P8-G01`):** Passing single-use iterators (`iter(BASELINE_CAPS)`, `iter(S)`, `iter(B)`) consumes the iterable in validation and silently zero-pads `caps` to `[0]*7` in `bio_rows` (flipping feasible LPs to infeasible), throws `ValueError`/`TypeError` or returns spurious `False` across Tiers 1–3, and causes `bio_failed_rows` to miss surplus-length checks while `bio_rows(L, short_caps, S)` zero-pads short sequences.

---

## 2. Independent Reproduction Summary (`a051b0e`)

| Check | Outcome | Observed Result |
| :--- | :--- | :--- |
| `lake build` | **PASS** | `56` jobs, exit `0`, `0` warnings |
| `AxiomAudit.lean` | **PASS** | `872` theorems (`700 + 172`), standard axioms only (`0` `sorryAx` / `ofReduceBool` / `trustCompiler` / `native_decide`) |
| `audits/phase-8/Phase8Attack.lean` | **PASS** | Exit `0`; all 12 executable Lean witnesses reproduced cleanly |
| `python -m unittest python/test_solve_and_emit.py` | **PASS** | `131/131` tests OK, `0` skips in `45.426s` (Anaconda Python `3.9.7` / SciPy `1.7.1`) |
| `Phase8-Handoff.md` Python replay | **PASS** | Exit `0`; `controls passed`; `42` stock/function extrema pairs and `640` seeded exact `SlabBox 5` comparisons matched `100%` |
| Witness byte-identity (`6/6` files) | **PASS** | `Witnesses` `5d565cfb`, `Phase4` `141f3fbb`, `Phase5` `edbce171`, `Phase6` `e2ab8d82`, `Phase7` `d24db049`, `Phase8` `8ea1df50` (`IDENTICAL=True` on all 6) |
| Frozen Phases 1–7 & Phase 8 historical targets | **PRESERVED** | All `30` Phase 1–7 targets + all `12` Phase 8 targets reproduced identically |

---

## 3. Primary Scientific & Regulatory References (Accessed `2026-12-15`)

| Topic | Authoritative Source | Year / Key Clause | URL |
| :--- | :--- | :--- | :--- |
| Humanitarian ration baseline | **The Sphere Handbook**, Appendix 6 (p. 260) | `2,100 kcal`, `53 g` (`10%`) protein, `40 g` (`17%`) fat, **`550 µg` Vitamin A** | https://spherestandards.org/wp-content/uploads/Sphere-Handbook-2018-EN.pdf#page=260 |
| Fiber metabolizable energy | **FAO Food and Nutrition Paper 77** | `8.0 kJ/g` (`2.0 kcal/g`) dietary fiber convention (mixed diet fermentability) | https://www.fao.org/fileadmin/templates/food_composition/images/Fenergymethods.pdf |
| DON PMTDI & derivatives | **JECFA 72nd Meeting Summary**, p. 11 | Group PMTDI `1 µg/kg bw/day` (`DON + 3-Ac-DON + 15-Ac-DON`); `DON-3-G` excluded; Group ARfD `8 µg/kg bw` | https://cdn.who.int/media/docs/default-source/chemical-safety/arsenic/summary72-rev.pdf#page=11 |
| DON wheat screen | **FDA Guidance: DON in Finished Wheat Products** | `1 ppm` (`1,000 ppb`) advisory level for finished human wheat products | https://www.fda.gov/regulatory-information/search-fda-guidance-documents/guidance-industry-and-fda-advisory-levels-deoxynivalenol-don-finished-wheat-products-human |
| Aflatoxin enforcement | **FDA CPG Sec. 555.400** | `20 ppb` total aflatoxins enforcement action level in human foods | https://www.fda.gov/regulatory-information/search-fda-guidance-documents/cpg-sec-555400-aflatoxins-human-food |
| Statutory adulteration | **21 U.S.C. § 342(a)(1)** | Statutory adulterated food provision (contains no numerical `20 ppb` constant) | https://uscode.house.gov/us/usc/119-154/t21/s342/ |
| Anti-blending rule | **21 CFR § 117.110(b)** | Mixing adulterated defect lots with clean lots is prohibited regardless of final defect level | https://www.ecfr.gov/current/title-21/section-117.110 |
| Mycotoxin sampling variance | **FAO Sampling Review (Ch. 5)** | Bulk commodity hot-spot heterogeneity dominates analytical error | https://www.fao.org/4/x5036e/x5036E0e.htm |
| Water activity vs moisture | **FDA Inspection Tech Guide: `a_w`** | Bulk `% moisture` does not determine microbial stability without water activity (`a_w`) | https://www.fda.gov/inspections-compliance-enforcement-and-criminal-investigations/inspection-technical-guides/water-activity-aw-foods |
| Adult lysine requirement | **WHO/FAO/UNU TRS 935**, Table 23 | `30 mg/kg bw/day` adult mean (`1.8 g/day` at `60 kg`) | https://iris.who.int/handle/10665/43411 |
| Protein digestibility (DIAAS/PDCAAS) | **FAO Protein Quality Report (FNP 92)** | Digestible amino acids / DIAAS supersede gross total amino acids | https://www.fao.org/ag/humannutrition/35978-02317b979a686a57aa4593304ffc17f06.pdf |
| Vitamin A UL | **IOM/NASEM DRI (2001), Vitamin A** | `3,000 µg/day` UL applies to **preformed** Vitamin A, not provitamin A carotenoids | https://www.ncbi.nlm.nih.gov/books/NBK222318/ |
| Free sugars limit | **WHO Guideline (2015): Sugars Intake** | `< 10%` total energy from all mono-/disaccharides added or free | https://www.who.int/publications/i/item/WHO-NMH-NHD-15.3 |

---

## 4. Complete Disposition Matrix (`P8-01`–`P8-12` & `P8-G01`)

| ID | ChatGPT Sev. | Gemini Sev. | Disposition | Blocking Phase 8? | Track | Benchmark Change? | Bryan Approval? |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`P8-01`** | High | **High** | **`ACCEPT — SPECIFICATION CORRECTION`** (**Option C**) | **Yes** | B | **Preserves all 12 historical `500 µg` targets; adds 7 designated `550 µg` Sphere 2018 witnesses** | **Yes** *(aligned with Bryan's preference)* |
| **`P8-02a`** | High | **High** | **`ACCEPT — SPECIFICATION CORRECTION`** | **Yes** | B | **No** (clarifies conservatism + adds parameterized `With` checks + regression) | No (additive) |
| **`P8-02b`** | Medium | **Medium** | **`DEFER`** | No | E | No | Deferred |
| **`P8-03`** | High | **High** | **`ACCEPT — DOCUMENTATION`** | **Yes** *(claims)* | B | **No** | No |
| **`P8-04`** | High | **High** | **`ACCEPT — BLOCKING`** | **Yes** | A | **No** | No |
| **`P8-G01`** | *(Gemini)* | **High** | **`ACCEPT — BLOCKING`** | **Yes** | A | **No** | No |
| **`P8-05`** | Medium | **Medium** | **`ACCEPT — NONBLOCKING`** | No | C | **No** (adds designated/frozen scenario wrappers) | No |
| **`P8-06`** | Medium | **Medium** | **`ACCEPT — NONBLOCKING`** | No *(prioritized)* | C | **No** (adds `checkBioScaleDeployable` + bridge) | No |
| **`P8-07`** | Low | **Low** | **`ACCEPT — NONBLOCKING`** | No | C | **No** (adds positive-energy ratio theorems) | No |
| **`P8-08`** | Medium | **Medium** | **`ACCEPT — DOCUMENTATION`** | No | D | **No** | No |
| **`P8-09`** | High sens. | **Advisory** | **`ACCEPT — DOCUMENTATION`** / **`DEFER`** | No | D / E | **No** (`bioDepotSheet` `90761/200000` preserved) | No |
| **`P8-10`** | Medium | **Medium** | **`ACCEPT — NONBLOCKING`** | No *(prioritized)* | C | **No** (adds `BioSlabLotCompliant` / `BioBoxLotCompliant`) | No |
| **`P8-11`** | Low | **Low** | **`ACCEPT — NONBLOCKING`** | No | D | **No** | No |
| **`P8-12`** | Medium | **Medium** | **`ACCEPT — DOCUMENTATION`** / **`DEFER`** | No | D / E | **No** | No |

### Detailed Finding-by-Finding Adjudication

#### `P8-01` — Sphere Handbook 2018 Vitamin A Reference (`550 µg` vs `500 µg`)
- **Reproduction & Sources:** Confirmed directly in Sphere 2018 Appendix 6 (PDF p. 260: `2,100 kcal`, `53 g` / `10%` protein, `40 g` / `17%` fat, **`550 µg` Vitamin A**). Affected lines: `SPEC.md:245,272`, `Phase8-Spec-and-Handoff.md:7,43`, `BiosecurityRation.lean:97-118,598`, `Phase8Witnesses.lean:6-9,255-267`, `python/solve_and_emit.py:3753-3758,4413-4416`. Verified `Phase8Attack.lean:20-29` and Python replay: at low box corner `low = [50, 348, 683/5, 473/10, 0, 79/50, 0]`, Vitamin A floor is `25509/50 = 510.18 µg/person-day`, **`39.82 µg` below `550 µg`**, flipping `evaluateBioDepotBatch` on `bioDepotSheet` to `.indeterminate` (failing Row `6`).
- **Root Cause & Significance:** `500 µg RAE` reflects Sphere 2011 / older WHO population planning figures, not Sphere 2018 Appendix 6 (`550 µg`). Affects **scientific specification validity** and regulatory attribution; does **not** indicate a Lean soundness error. Note also that Sphere 2018's rounded `53 g` protein (`52.5 g` exact at `10%` of `2,100 kcal`) and `40 g` fat (`39.67 g` exact at `17%` of `2,100 kcal`) are well-captured by the `≥ 10%` and `≥ 17%` energy shares.
- **Options Evaluation:**
  - *Option A (Relabel `500 µg` house profile only):* Reproducible and zero proof effort, but leaves the Phase 8 showcase miscalibrated against the current 2018 Sphere standard it set out to verify.
  - *Option B (Replace `defaultBioLimits.minVitAUg` to `550` in place):* Scientifically cleaner going forward, but invalidates and erases the frozen 12-target `SPEC.md §11.4` ledger (`282834276453/631313576500`, `90761/200000`, etc.).
  - *Option C (Recommended & approved: Preserve `500 µg` historical ledger AND add designated `sphere2018BioLimits` at `550 µg`):* Preserves complete historical reproducibility (`SPEC.md §11.4`), proves scientific agility by certifying a clean `550 µg` profile, and avoids altering historical certificates.
- **Independently Verified `550 µg` Option C Exact Targets (Python / SciPy exact LP rebuild, ready for `--emit-phase8`):**
  - `550 µg` Nominal opt: `151816069207/444962700000` (`$0.341188/person-day`)
  - `550 µg` Box opt: `293805435141/620369256500` (`$0.473598/person-day`)
  - `550 µg` Slab opt: `71587451082/157828394125` (`$0.453578/person-day`, `+$0.005569/person-day` vs `500 µg`)
  - `550 µg` `1,000`-pd Scale opt: `11570648967967/25252543060000` (`$0.458197/person-day`, `x_j ≥ τ_j` holds on all 7 bins)
  - `550 µg` `0.1 kg` Depot Sheet (`[51, 349, 1377/10, 237/5, 0, 19/10, 0]` kg = `587.0 kg`): `91833/200000` (`$0.459165/person-day`; worst VitA `557.68 µg >= 550`, `protShare` slack `859/10000`, DON worst `59.995 µg <= 60`, `kcal` worst `2100.0448`, `cornCap` `0`)
  - `550 µg` Rescue min-cost: `40434620271747/75707063600000` (`$0.534093/person-day`); Rescue min-mass: `888004455877/1783815116000` (`0.497812 kg/person-day`).

#### `P8-02` — Fiber Energy Factor (`0 kcal/g`) & Share Conservatism
- **Reproduction & Sources:** `BiosecurityRation.lean:258-275,543-545,594-596`, `SPEC.md:242,245`. Reproduced `Phase8Attack.lean:31-53`: at `corner 0 = [50, 350, 683/5, 477/10, 0, 81/50, 0]` with admissible `lots`, `rowSlack 3 = 1/10000 kcal/day`, fiber is `158769/5000000 = 0.0317538 kg/day`, and under FAO FNP 77 (`2 kcal/g` fiber = `2000 * fiber`), protein share becomes `(4000 * 0.058169) / (2326.759 + 63.5076) ≈ 9.734% < 10%`.
- **Adjudication Split:**
  - **`P8-02a` (`ACCEPT — SPECIFICATION CORRECTION`, Blocking, Track B):** Assigning `0 kcal/g` to fiber is conservative ONLY for Row `2` (`kcal ≥ minKcal`) and is **anti-conservative** for minimum energy-share rows (`protShare`, `fatShare`), because fiber increases total metabolizable energy without adding protein or fat. Immediate remediation must: (1) correct conservatism descriptions across `BiosecurityRation.lean`, `Phase8Witnesses.lean`, and `SPEC.md §11.5`; (2) introduce parameterized `bKcalKWith`, `bProtShareKWith`, `bFatShareKWith` (taking fiber energy factor `fibKcalKg : Rat`) proving `bProtShareK = bProtShareKWith 0`; and (3) regress `corner 0` under `0` vs `2000 kcal/kg` (FAO FNP 77 sensitivity convention). Preserves all signed-Lagrangian bridges and existing benchmarks.
  - **`P8-02b` (`DEFER`, Track E):** Full robust formulation over uncertain fiber fermentability `[0, 2000] kcal/kg`.

#### `P8-03` — JECFA Group DON PMTDI vs Parent-DON Budget & FDA Wheat Advisory Scope
- **Reproduction & Sources:** Confirmed JECFA 72nd (2010, p. 11: group PMTDI `1 µg/kg bw/day` for **DON + `3-Ac-DON` + `15-Ac-DON`**, excluding `DON-3-glucoside`; group ARfD `8 µg/kg bw`), FDA 2010 DON advisory (`1 ppm` finished wheat products for human consumption), and `Phase8Attack.lean:55-58`. Note: `60 µg/day` equals the `60 kg` adult group PMTDI only when modified forms and non-ration background diet are zero.
- **Disposition (`ACCEPT — DOCUMENTATION`, Blocking for claims, Track B):** Re-label Row `8` consistently as a **parent-DON-only ration budget (`≤ 60 µg/person-day`, `60 kg` reference adult, zero background diet, excluding `3-Ac-DON`, `15-Ac-DON`, `DON-3-glucoside`)** and clarify FDA `1 ppm` applies to finished wheat products (`wheat_flour`) while non-wheat `≤ 1,000 ppb` screens represent project screening policy.

#### `P8-04` & `P8-G01` — Python Iterator Consumption & Short-Sequence Bugs
- **Reproduction:** Independently reproduced in Python replay (`build_bio_lp(L, iter(C), S)` -> `b[11:] == [0]*7` -> `status == 2` infeasible; `build_bio_scale_lp(L, iter(C), S, P)` -> `status == 2`; `bio_depot_failures(L, C, iter(S)|iter(B), ...)` -> `[1,2,5,6]`; `bio_failed_rows(L, C, S, unit + [1]) == []`) AND independently discovered **`P8-G01`** missed by Gate 3:
  - `check_bio_depot_batch(L, iter(C), S, P, B)` crashes with `ValueError`;
  - `check_designated_bio_depot_batch(L, iter(C), S, P, B)` silently returns `False` on valid inputs;
  - `check_frozen_bio_depot_sheet(iter(S), B)` returns `False` on valid inputs, and `(S, iter(B))` crashes with `TypeError: object of type 'tuple_iterator' has no len()`;
  - `bio_rows(L, C[:3], S)` silently zero-pads missing caps (`b[14:] = [0,0,0,0]`).
- **Root Cause & Disposition (`ACCEPT — BLOCKING`, Track A):** Entry points re-traverse caller iterators or silently zero-pad short lists instead of materializing once (`tuple`/`list`) and enforcing exact `len(caps) == len(ss)` and `len(xs) == len(ss)`. Minimal fix: add `_bio_seq` / `_bio_fracs` materialization once at every Phase 8 Python entry point (`bio_stocks_valid`, `require_bio_stocks`, `bio_rows`, `build_bio_lp`, `evaluate_bio`, `bio_failed_rows`, `bio_depot_valid`, `build_bio_scale_lp`, `bio_depot_inputs_valid`, `bio_depot_failures`, `check_bio_depot_batch`, `check_designated_bio_depot_batch`, `check_frozen_bio_depot_sheet`), raise `ValueError` on mismatched lengths in `bio_rows`/`bio_failed_rows`, and test `list`/`tuple`/generator equivalence across all Tier 1–3 functions.

#### `P8-05` — Positional Inventory Binding & Supply-Shock Scenario Identity
- **Reproduction & Disposition (`ACCEPT — NONBLOCKING`, Track C):** Reproduced `Phase8Attack.lean:69-80` (`dup` puts two `dried_lentils` lots in positions `0` and `2`, summing to `0.1886 > 0.15`; `perm` allows `[190, 349, 0, ...]` to pass `shockCaps`). Tier 2/3 depot checkers (`checkDesignatedBioDepotBatch` / `checkFrozenBioDepotSheet`) **already block both** via canonical roles + distinct trimmed names (`des dup dupMass = .invalid`). For continuous ration APIs, add `checkDesignatedBioScenario` / `evaluateDesignatedBioScenario` (requiring canonical roles + distinct trimmed names) and frozen scenario wrappers in `Phase8Witnesses.lean` (`evaluateFrozenBaselineRation`, `evaluateFrozenShockRation`, `evaluateFrozenRescueRation`) bound to `stocks7`. Full binding matrix in §6.

#### `P8-06` — Continuous Scale Optimality vs Executable Exact Nonnegative Depot Box
- **Reproduction & Disposition (`ACCEPT — NONBLOCKING`, Prioritized Track C):** Reproduced `Phase8Attack.lean:82-93`: when `cap_2 = 1/1000 = τ_2`, `bioScaleRhs` sets `x_2 ≤ 0` (`checkBioScaleOptimal` accepts `x = [0.52, 0]`), while `checkBioDepotBatch` requires `P * τ_2 ≤ M_2` (`M_2 ≥ 1`), creating an empty physical-executability set (open bins require `2 * τ_j ≤ cap_j`). Preserve `buildBioScaleLP` and `scaleCert` unchanged; add `checkBioScaleDeployable` (requiring `checkBioScaleOptimal` ∧ `∀ j < n, τ_j ≤ x_j ∧ (τ_j = 0 → x_j = 0)`) plus bridge theorem `checkBioScaleDeployable_implies_depot` proving `masses := P * x` passes `checkBioDepotBatch`.

#### `P8-07` — Custom `minKcal = 0` Makes Energy-Share Ratios Vacuous
- **Reproduction & Disposition (`ACCEPT — NONBLOCKING`, Track C):** Reproduced `Phase8Attack.lean:95-101`: `nullLimits` (`minKcal = 0`) passes `[(ash, 1/2)]` because `0 ≤ 0` in cleared inequalities (`bProtShareK` / `bFatShareK`). Preserve `0 ≤ lim.minKcal` in `checkBioLimitsValid` so cleared custom specs keep working, document that cleared-energy-share inequalities represent actual percentage ratios ONLY when `0 < bRealSum bKcalK b r`, and prove explicit theorems `bioCompliant_protShare_ge` and `bioCompliant_fatShare_ge` under `0 < bRealSum bKcalK b r` (discharged automatically when `0 < lim.minKcal`).

#### `P8-08` — Quarantine Policy, Legal Adulteration Status, Sampling & Moisture Stability
- **Reproduction & Disposition (`ACCEPT — DOCUMENTATION`, Track D):** Verified FDA CPG Sec. 555.400 (`20 ppb`), `21 U.S.C. § 342(a)(1)` (no numeric threshold in statute), `21 CFR § 117.110(b)` (anti-mixing prohibition regardless of blended defect level), FAO mycotoxin hot-spot sampling heterogeneity, and FDA `a_w` guidance (`wheat` `13.5%` / `maize` `13.0%` individual moisture ceilings). Preserve strict `checkBioCommodityValid` rejection (`Phase8Attack.lean:103-107`, D1); update `BiosecurityRation.lean`, `Phase8Witnesses.lean`, and `SPEC.md §11.5` wording to cite `21 CFR 117.110(b)` explicitly and clarify that lot rejection is a conservative COA/interval screen, not a legal adulteration finding, supplier authentication, representative bulk sampling validation, or `a_w`/microbial shelf-life certification.

#### `P8-09` — Physical Margins & Out-of-Box Operational Sensitivities
- **Reproduction & Disposition (`ACCEPT — DOCUMENTATION` Track D + `DEFER` Track E):** Independently verified all four tight margins on `bioDepotSheet` (`[51, 349, 688/5, 95/2, 0, 8/5, 0]` kg): Row `3` `protShare` = `1/10000 kcal/day` (`1/8982 kg ≈ 0.1113 g` oil, `1/475 kg` wheat, `1/926 kg` cornmeal, `1/5358 kg` lentils, `1/1920 kg` premix, or `1 ppm` maize protein-for-fiber swap); Row `12` cornmeal cap = `0 kg` (`349 + 1 = 350 kg`); Row `8` DON = `1/100 µg/day` (`1/28 kg` wheat); Row `2` kcal = `703/5000 kcal/day` (`0.1406 kcal/day`); plus equal-mean portion heterogeneity (`99.9%`/`100.1%`). Keep historical `90761/200000` sheet unchanged; add explicit multi-margin disclosure + batch-mean vs individual-portion homogeneity warning on `bio_depot_sound`, regress `1/8982 kg` oil `protShare` corner and `cornmeal` cap equality in `Phase8Gate3`, and defer operational guardband optimization & portion variability to Track E.

#### `P8-10` — Standalone `BioCompliant` Predicate Premise Clarity
- **Reproduction & Disposition (`ACCEPT — NONBLOCKING`, Prioritized Track C):** Reproduced `Phase8Attack.lean:117-134`: `BioCompliant` intentionally isolates ration/limit constraints from `RealizesBio` (`BioSlabCompliant` / `BioBoxCompliant` universally quantify over `RealizesBio` / `RealizesBioBox`, so **all end-to-end soundness theorems remain 100% protected**). Clarify `BioCompliant` docstring, define combined realized-lot compliance predicates `BioSlabLotCompliant` (`RealizesBio b r ∧ BioCompliant ...`) and `BioBoxLotCompliant` (`RealizesBioBox b r ∧ BioCompliant ...`), prove `bioSlabCompliant_iff_lot` / `bioBoxCompliant_iff_lot`, and regress `¬ BioSlabLotCompliant` on the `P8-10` `weakFood`/`fake` witness.

#### `P8-11` — Variation-Selector (`Mn`) Invisible Identifier Hygiene
- **Reproduction & Disposition (`ACCEPT — NONBLOCKING`, Track D):** Reproduced `Phase8Attack.lean:136-138` and Python replay: `\ufe0f` (`Mn` combining variation selector) evades `(Cc, Cf)` and `all(cat[0] in ("C", "Z"))` filters (`des aliasStock bioDepotSheet = .verified`). Tighten `validate_bio_csv` to reject any name whose characters all lie in `("C", "Z", "M")` (blocking standalone combining marks / variation selectors like `\ufe0f` or `\u0301`), while preserving legitimate accented/combining international names (`maïs`, `avoine_é`, `e\u0301` when attached to a visible base letter; note `NFKC` or duplicate-NFC checks stay intact). Keep Lean `bioTrimName` ASCII-only for kernel reducibility and document boundary.

#### `P8-12` — Nutrient Proxies & Explicit Scientific Boundaries
- **Reproduction & Disposition (`ACCEPT — DOCUMENTATION` Track D + `DEFER` Track E):** Confirmed WHO/FAO/UNU TRS 935 Table 23 (`30 mg/kg/day` lysine), FAO DIAAS/PDCAAS report, IOM/NASEM 2001 preformed Vitamin A `3,000 µg` UL vs RAE activity unit, WHO 2015 total free sugars, and `Phase8Attack.lean:140-144` (`toy` non-sugar carbohydrate example, `400,000 µg/kg` Vit A lot passing validation). Retain exclusions; clarify `< 0.03%` trace mass is CSV-specific (not a kernel constraint), `minLysineG` is gross compositional lysine (no DIAAS/PDCAAS), RAE is activity not compound mass, `maxSugarKg` constrains `.sugarStaple` role only, and `maxVitAUg` applies IOM's preformed UL conservatively to total RAE. Defer DIAAS, cooking retention, full micronutrients, and vulnerable cohorts to Track E.

---

## 5. Independent Mathematical Soundness Review

Audited all 17 core components of `BiosecurityRation.lean` independently:
- `SlabBox 5` constructive non-emptiness (`checkBioRationValid_nonempty` via `exists_inSlab`) — **sound**.
- `bSlabUpper`/`bSlabLower` (`SlabCore.slabUpper 5`) & `bProtShareK_eval`/`bFatShareK_eval` — **sound**. Note: the `640` random + `42` stock/functional vertex comparisons confirm exact numerical agreement on sampled instances and do **not** constitute a universal Lean attainment proof (deferred to Track E).
- Trace containment `bioLysine_le_protein`, weighted-average theorems `bioCompliant_avgAflatoxin_le` and `bioCompliant_avgMoisture_le`, LP/dual/Farkas bridges (`bioSlabLP_*`, `evaluateBioWithFarkas_length*`), `bioScaleRhs` clamping, `checkBioDepotBatch_sound`, and `checkBioDepotBatch_nonempty` — **all sound**.
- Only newly discovered integration gap beyond `P8-01`–`P8-12` is **`P8-G01`** (bundled with `P8-04` above).

---

## 6. Inventory & Verification-Tier Binding Matrix

| Property | Tier 1 Generic (`evaluateBio*` / `evaluateBioDepotBatch`) | Tier 2 Designated (`evaluateDesignatedBioDepotBatch` + proposed `evaluateDesignatedBioScenario`) | Tier 3 Frozen (`evaluateFrozenBioDepotSheet` / `checkFrozenBioBenchmark` + proposed scenario wrappers) |
| :--- | :--- | :--- | :--- |
| Default nutritional limits (`Lbio` vs `sphere2018BioLimits`) | Caller-supplied | Bound (`defaultBioLimits` or `sphere2018BioLimits`) | Bound (`defaultBioLimits` or `sphere2018BioLimits`) |
| Canonical commodity roles (`7` ordered) | Not checked | **Bound** (`isCanonicalBioRoles`) | **Bound** (via `stocks7`) |
| Commodity list identity (`stocks7`) | Caller-supplied | Any matching canonical roles + distinct trimmed names | **Bound** (`stocks7` in depot/scenario frozen wrappers; Python `tuple(ss) == FROZEN_BIO_STOCKS`) |
| Duplicate-name metadata consistency | **Checked** (`checkBioDuplicatesConsistent`) | Stronger: **strictly distinct** (`checkBioNamesTrimmedDistinct`) | Distinct (`stocks7`) |
| COA intervals & Layer-1 quarantine | **Checked** (`checkBioCommodityValid`) | **Checked** | **Bound** (`stocks7`) |
| Stock-cap vector (`caps`) | Caller-supplied (`len = n`, `≥ 0`) | Bound (`baselineCaps`) | Bound (`baselineCaps` / `shockCaps` / `rescueCaps` per scenario) |
| Named supply-shock attribution | Not bound (`P8-05` Attack `perm`/`dup`) | **Bound** via proposed `checkDesignatedBioScenario` | **Bound** via proposed frozen scenario wrappers (`stocks7`) |
| Batch-person count (`P = 1000`) & `taus` | Caller-supplied (`P > 0`, `τ ≥ 0`) | **Bound** (`defaultBioDepot`) | **Bound** (`defaultBioDepot`) |
| Exact nonnegative box (`Pτ ≤ M`) & closed bins | **Checked** (`checkBioMassBox`) | **Checked** | **Checked** |
| Mass grid (`0.1 kg`, `gridDen = 10`) | Not checked | **Checked** (`checkBioOnGrid 10`) | **Checked** |
| Exact published mass vector equality | No (any feasible sheet) | No (any valid designated sheet) | No — certifies **any** qualifying sheet over `stocks7` (`bioDepotSheet` verified separately) |

---

## 7. Scientific & Mathematical Assurance Matrix

| Assurance Layer | Established by Lean | Assumed Input | External Validation Required | Outstanding Finding |
| :--- | :--- | :--- | :--- | :--- |
| **Mathematical feasibility** | Exact LP primal / worst-corner verification (`decide +kernel`) | Model equations (`18` rows) | Independent spec review | None (`P8-04` Python fixed in Track A) |
| **Mathematical optimality** | Exact weak + strong duality (`ε = 0`) over encoded LP | Objective vector (`cost` or `[1]*n`) | None | `P8-06` scale vs deployability boundary |
| **Infeasibility certification** | Exact Farkas ray (`y ≥ 0`, `yᵀA ≤ 0`, `yᵀb > 0`) | Cap vector `caps` passed | Verify caller built intended `caps` (`P8-04`, `P8-05`) | `P8-04`, `P8-G01`, `P8-05` |
| **Inventory availability** | Positional cap constraints `x_j ≤ caps[j]` | Real physical depot stocks match `caps` | Physical warehouse audit / ERP inventory | `P8-05` |
| **Nutritional composition** | Exact `SlabBox 5` bounds + `lysine ≤ 1000*protein` | Proximate COA & trace bounds | Accredited lab proximate/AA assays | `P8-02a`, `P8-10` |
| **Nutritional adequacy** | Satisfaction of `BioLimits` thresholds | `BioLimits` numbers, `60 kg` adult, digestibility, `0`/`2` kcal fiber | Clinical/humanitarian nutrition review (Sphere, FAO, WHO) | **`P8-01` (`550 µg`)**, `P8-02a`, `P8-07`, `P8-12` |
| **Nutrient bioavailability** | **None** | `100%` unadjusted gross lysine/Vit A/Atwater | DIAAS/PDCAAS digestibility, cooking retention | `P8-12` (Track E) |
| **Toxicological ref applicability** | Parent DON sum `≤ maxDonUg`; per-lot cap checks | `60 µg` ceiling, zero background diet | JECFA (`3-Ac`/`15-Ac` DON, `DON-3-G`), population bw | **`P8-03`** |
| **Supplier COA validity** | Consistency across duplicate rows | Honest vendor COAs & lot provenance | Vendor qualification, audit, Chain of Custody | `P8-08`, `P8-11` |
| **Lot acceptance** | Rejects `afl.hi > 20`, `don.hi > 1000`, `lys.hi > 1000*prot.lo` | Analytical bounds reflect actual lot | Representative FAO mycotoxin sampling plan | `P8-08` |
| **Weighing robustness** | Exact `±Pτ` nonnegative `MassBox` soundness | Scale error stays within `±Pτ`, closed chutes stay `0` | Scale calibration, SOPs, operator QC | `P8-06`, `P8-09` |
| **Individual ration uniformity** | Batch mean `(∑ m_j / 1000)` only | Homogeneous mixing & equal `1/1000` division | Mixer CV studies, scoop/portion checkweighing | `P8-09` (Track E) |
| **Shelf stability** | Weighted-average bulk moisture `≤ 12%` | Bulk moisture intervals hold in storage | Water activity (`a_w ≤ 0.60`), accelerated shelf-life | `P8-08` |
| **Humanitarian deployment readiness** | **None** (mathematical core only) | All external evidence above | Field trial, Sphere/WFP programmatic sign-off | All external layers above |

---

## 8. Decision Requiring Bryan's Approval & Closure Conditions

- **Approval Item (`P8-01`, Option C — aligned with Bryan's stated recommendation):** Approve preserving the 12 historical `500 µg` (`defaultBioLimits`) Phase 8 targets explicitly relabeled as a `historical 500 µg / Sphere 2011 house profile`, and adding an additive **`SPEC.md §11.5` Sphere 2018 (`550 µg` Vitamin A) Addendum** (`sphere2018BioLimits`, designated wrappers, and 7 kernel-checked exact rational targets) without modifying any historical benchmark rational in Phases 1–8.
- **Phase 8 Closure Conditions (Must All Hold Before Gate 3 Closeout):**
  1. **Track A (`P8-04`, `P8-G01`) complete:** Materialize-once + strict length checks on all Phase 8 Python entry points; generator/iterator/list/tuple equivalence verified.
  2. **Track B (`P8-01` Option C, `P8-02a`, `P8-03`) complete:** `sphere2018BioLimits` (`550 µg`) exact targets verified & kernel-checked alongside preserved historical `500 µg` ledger; parameterized fiber-energy share functionals + `corner 0` `0` vs `2 kcal/g` regression added; DON/FDA/JECFA wording corrected.
  3. **Track C (`P8-05`, `P8-06`, `P8-07`, `P8-10`) complete:** `checkBioScaleDeployable` + bridge theorem, `BioSlabLotCompliant`/`BioBoxLotCompliant` + equivalence theorems, positive-energy ratio share theorems, and designated/frozen scenario wrappers added and regressed.
  4. **Track D (`P8-08`, `P8-09`, `P8-11`, `P8-12`) complete:** `\ufe0f` combining-mark-only rejection in `validate_bio_csv`, multi-margin (`1/8982 kg` oil `protShare`, `0 kg` cornmeal cap) regressions, and full documentation boundaries updated.
  5. **Invariants preserved:** `lake build` (`0` warnings), `AxiomAudit.lean` (standard axioms only, `0` `sorryAx`/`native_decide`/`ofReduceBool`), `Phase5Attack` (`0`), `Phase6Attack` (`1`, 7 errors), `Phase7Attack` (`0`), `Phase8Attack` (`0`), `test_solve_and_emit.py` (`0` skips), `6/6` byte-identical witness files (`Witnesses`..`Phase7Witnesses` completely untouched; `Phase8Witnesses` regenerated via `--emit-phase8` with all 12 historical targets preserved + new `550 µg` witnesses).
