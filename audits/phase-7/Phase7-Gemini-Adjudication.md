# Phase 7 Gate 3: Independent Adjudication Report

**Date:** 2026-12-15
**Auditor / Architect:** Gemini
**Repository:** `C:\Users\bryan\dev\robust-formulation-lean` (`main`, local, unpushed)
**Audited Gate 3 Commit:** `d868e9dc2e1fc031b92e969d87c1ad3bcc2be227` (`d868e9d`)
**Evaluated Phase 7 Baseline:** `67744198ae675098ba6ac65fea57bbae961b6a5a` (`6774419`)
**Spec Contract:** `SPEC.md §10` (`6845cc4`), `data/cpg_bar_ingredients.csv`

---

## 1. Executive Assessment

Core Lean 4 mathematical soundness (`SlabCore.lean`, `CpgLabeling.lean` theorems, PoR binding, weak duality, `MassBox` ratio clearing, Farkas infeasibility) is **NOT compromised**. Every Lean certificate, vertex extremum, and `SlabBox 7` signed-Lagrangian dual bound compiled and checked cleanly in the kernel.

However, **Phase 7 MUST REMAIN OPEN pending remediation** because the Gate 3 audit uncovered four release-blocking defects (plus two Gemini-discovered extensions) across Python input parity, object immutability, witness emitter integrity, and the regulatory boundary between FDA enforcement tolerances and representative Nutrition Facts rounding:

1. **Blocking Python dimension & arity bypass (`P7-01`, `P7-G02`):** Python `cpg_line_valid`, `cpg_slab`, `g_slab_upper/lower`, `g_box_upper/lower`, and `nominal_cpg` do not enforce 7-coordinate length or 2-element interval arity. An 8-coordinate `salt` record creates a phantom `0.002` protein lower bound via `zip` truncation, letting a physically protein-deficient sheet (`800056/250025 g/bar < 3.2 g`) pass Tier 2 `check_designated_cpg_batch`, while 1-element intervals crash `cpg_line_valid` with `IndexError`.
2. **Blocking Nutrition Facts rounding mismatch (`P7-02a`):** The frozen `defaultCpgLabel` (`120 kcal, 2.5 g fat, 1 g sat fat, 6 g fiber, 4 g protein, 120 mg sodium`) satisfies all FDA `101.9(g)(4)–(5)` enforcement bounds across every admissible lot and weighing, **but three declarations fail ordinary `101.9(c)` representative rounding** on the batch nominal composition—most critically **`120 mg` sodium**, which is mathematically unreachable across the entire modeled batch box (conservative max `1037608/9939 ≈ 104.398 mg < 117.5 mg` needed to round to `120 mg`). Per Bryan's direction, we adopt **Option A + Option B**: preserve all 10 frozen benchmarks explicitly as an enforcement-tolerance suite and add an independent exact-rational representative-rounding checker (`checkCpgRepRounding`).
3. **Blocking emitter placeholder corruption (`P7-04`, `P7-G01`):** `run_pipeline_phase7` substitutes `@@key@@` sequentially across serialized ingredient data, rewriting accepted CSV name `lot_@@nominal_float@@` to `lot_2.242913`, crashing on valid names like `lot_@@foo@@`, and emitting a canonical `data/cpg_bar_ingredients.csv` header for custom CSV runs.
4. **Blocking Python live `__dict__` alias (`P7-05`):** Even though containers are frozen tuples/mappings, `vars(DEFAULT_CPG_LABEL)["protein"] = Fraction(3)` silently relaxes Tier 3 `check_frozen_cpg_batch_sheet` on `risky` because Python `3.9.7` `@dataclass(frozen=True)` still allocates `__dict__` unless `__slots__` is declared.

---

## 2. Independent Verification Results (Reproduced on `d868e9d`)

Executed in `C:\Users\bryan\dev\robust-formulation-lean` with Anaconda Python `3.9.7` / SciPy `1.7.1`:

| Check | Command / Scope | Independent Result |
| :--- | :--- | :--- |
| Lean build | `lake build` | **50 jobs**, exit `0`, **0 warnings** |
| Axiom audit | `lake env lean RobustFormulation/AxiomAudit.lean` | **684 theorems**, exit `0`, standard axioms only (`0` `sorryAx` / `ofReduceBool` / `trustCompiler` / `native_decide`) |
| Gate 3 Lean attack | `lake env lean audits/phase-7/Phase7Attack.lean` | Exit `0` (clean compilation reproducing all Lean propositions) |
| Python test suite | `python -m unittest python/test_solve_and_emit.py` | **104/104 OK**, `0` skips (`5.566s`) |
| Complete Handoff replay | UTF-8 direct exec of `Phase7-Handoff.md` Python block | Exit `0`: **600/600** seeded exact `SlabBox 7` extrema + **42/42** benchmark ingredient/function extrema |
| Additional probes | Arity (`len 1/3/5/6/9`), `lot_@@foo@@`, slotted dataclasses, rounding bins | Reproduced `P7-G01` crash, `P7-G02` `IndexError`/truncation, `Python 3.9.7` `__slots__` block |
| Frozen benchmarks | All 12 meat + 8 dairy + 10 CPG targets | **30/30 preserved** identically |

---

## 3. Complete Disposition Matrix

| ID | ChatGPT Severity | Independent Severity | Disposition | Track | Summary |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **P7-01** | High | **High** | **ACCEPT — BLOCKING** | Track A | Python `cpg_line_valid` / `cpg_slab` / LP helpers fail to enforce `len(comp) == 7` & `len == 2` intervals; 8-coord salt yields phantom `0.002` protein floor & Tier 2 false pass on `risky` (`800056/250025 g/bar` fail). |
| **P7-G02** | *(Gemini extra)* | **High** | **ACCEPT — BLOCKING** | Track A | `cpg_line_valid` crashes (`IndexError`) on 1-element intervals, returns `True` on 3-element intervals; `nominal_cpg` accepts 6-coord `nominal`; `g_slab_upper/lower` & `g_box_upper/lower` truncate mismatched `k` via `zip`. |
| **P7-02a** | High | **High** | **ACCEPT — BLOCKING** | Track B | `120 mg` sodium, `1 g` sat fat, `6 g` fiber fail ordinary `101.9(c)` rounding on nominal panel; max sodium `1037608/9939 < 104.4 mg`. Adopt **Option A + Option B**: preserve frozen benchmarks + add `checkCpgRepRounding`. |
| **P7-02b** | High | **Medium** | **ACCEPT — NONBLOCKING** | Track B | Case B1 (`LcaseB1` `declFiber = 0` on `5.6 g` fiber) is a valid diagnostic toggle, but must be documented as diagnostic-only and rejected by `checkCpgRepRounding` (`= false`). |
| **P7-03** | Medium | **Medium** | **ACCEPT — DOCUMENTATION** | Track B *(ext. Track D)* | Generic `servingG = 30` does not enforce RACC `≤ 30 g` per-50 g side-clauses (`101.61(b)(4)`, `101.62(b)(2)`). Designated `40 g` grain-bar RACC profile is correctly scoped; document `40 g` RACC assumption explicitly. |
| **P7-04** | Medium | **Medium** | **ACCEPT — BLOCKING** | Track A | Sequential `text.replace(f"@@{k}@@", ...)` mutates accepted CSV name `lot_@@nominal_float@@` -> `lot_2.242913`; custom CSV outputs falsely declare canonical `data/cpg_bar_ingredients.csv` provenance. |
| **P7-G01** | *(Gemini extra)* | **Medium** | **ACCEPT — BLOCKING** | Track A | Accepted CSV name `lot_@@foo@@` crashes `run_pipeline_phase7` at `if "@@" in text`. Fix jointly with `P7-04` via single-pass `re.sub` + template key validation. |
| **P7-05** | Medium | **Medium** | **ACCEPT — BLOCKING** | Track A | `vars(DEFAULT_CPG_LABEL)["protein"] = F(3)` alters live shared `__dict__` and makes Tier 3 accept `risky`. Fix via Python 3.9.7-compatible explicit `__slots__` on `@dataclass(frozen=True)` + Tier 3 independent reference check. |
| **P7-06** | Medium | **Medium** | **ACCEPT — DOCUMENTATION** | Track B *(ext. Track D)* | Disclose external assumptions beside claims: FDA fiber eligibility (`101.9(c)(6)(i)` & enforcement discretion), low-quality protein `< 20%` PDCAAS trigger (`101.9(c)(7)`), Atwater partition/no sugar alcohols (`101.9(c)(1)(i)(C)`), and 3-nutrient cholesterol exclusion (`101.13(h)(1)`). |
| **P7-07a** | Low | **Low–Medium** | **ACCEPT — NONBLOCKING** | Track C | Tighten `validate_cpg_csv` schema to exact `CPG_HEADERS` + optional `notes` column; reject unknown headers and surplus data cells (`None in row`). |
| **P7-07b** | Low | **Low** | **ACCEPT — NONBLOCKING** | Track C | Reject Unicode `Cc`/`Cf` controls and invisible/whitespace-only identifiers (`\u200b`, `\u0081`) in `validate_cpg_csv`; document intentional contrast with Lean kernel-reducible ASCII `cpgTrimName`. |
| **P7-08** | Advisory | **Advisory** | **ACCEPT — DOCUMENTATION** | Track C *(ext. Track D)* | Record `23/475 kg ≈ 48.421 g` almond-butter out-of-box sensitivity (`48 g` passes, `49 g` fails) on `cpg_batch_sound` docstring without altering frozen targets. |
| **P7-09** | Informational | **Informational** | **ACCEPT — VERIFIED CONTROL** | Track C *(ext. Track D)* | Three-tier bindings, PoR checks, mass closure, and 600+42 `SlabBox 7` checks confirmed sound. Clarify Tier 3 certifies qualifying sheets over `bars7` (not equality to `cpgBatchSheet`). |

---

## 4. Detailed Technical Findings & Primary Regulatory Citations

### 4.1 `P7-01` & `P7-G02` — Dimension and Arity Parity Gaps
- **Evidence:** `solve_and_emit.py:2622-2634, 2869-2890, 2933-2943, 2990-3090`, `CpgLabeling.lean:50-74, 153-154, 573-586`, `Phase7Attack.lean:17-34`.
  - 8-coordinate salt (`salt.comp[:6] + ((0,0), salt.comp[-1])`): `cpg_line_valid` summed 8 coordinates while `cpg_rows` / `g_slab_lower` consumed 7 via `zip`, inventing a false `0.002` (`1/500`) protein lower bound for salt and passing Tier 2 on `risky` (`[290.4, 17.3, 39.3, 28.8, 10.6, 111, 2.6]` kg) even though adverse weighing `miss` (`[289.9, 17.8, 39.8, 28.3, 10.1, 111.5, 2.65]` kg) delivers `800056/250025 g/bar < 16/5 g` (`row [15]`).
  - `P7-G02` extended probes: `comp_iv_len3` returned `True`, `comp_iv_len1` and `na_len1` crashed with `IndexError`, `nominal_cpg(bad_nom6)` returned `cpg_line_valid == True` on 6 coords, and `g_slab_upper((1,)*5, I[0])` returned `237/250` via silent `zip` truncation.
- **Cross-phase note (Phase 5–6 untouched):** `box_upper` (`solve_and_emit.py:1329-1331`) and `slab_upper_vec` (`1334-1341`) also use `zip`, so Phase 5/6 helpers rely on typed 3-/4-field helpers or validated dataclasses rather than shape-checked wrappers. Per project invariants, Phase 1–6 code remains frozen; all Phase 7 entry points (`cpg_line_valid`, `cpg_slab`, `g_slab_upper/lower`, `g_box_upper/lower`, `nominal_cpg`) must enforce strict arity/dimension checks locally.

### 4.2 `P7-02a` & `P7-02b` — Nutrition Facts Rounding vs. Enforcement Tolerances (Priority Regulatory Adjudication)
- **Independently Verified Nominal Batch Panel (`cpgBatchSheet`, `40 g` serving):**
  - Calories: `621319/5000 = 124.2638 kcal` -> ordinary `101.9(c)(1)` rounds to **`120 kcal`** (matches frozen `120 kcal`).
  - Total Fat: `57279/25000 = 2.29116 g` -> ordinary `101.9(c)(2)` rounds to **`2.5 g`** (matches frozen `2.5 g`).
  - Saturated Fat: `8202/15625 = 0.524928 g` -> ordinary `101.9(c)(2)` rounds to **`0.5 g`** (frozen declares `1 g`, mismatch).
  - Dietary Fiber: `35379/5000 = 7.0758 g` -> ordinary `101.9(c)(6)` rounds to **`7 g`** (frozen declares `6 g`, mismatch).
  - Protein: `249817/62500 = 3.997072 g` -> ordinary `101.9(c)(7)` rounds to **`4 g`** (matches frozen `4 g`).
  - Sodium: `11641/125 = 93.128 mg` -> ordinary `101.9(c)(4)` rounds to **`95 mg`** (frozen declares `120 mg`, mismatch; conservative max over entire batch weighing + sodium box is `1037608/9939 ≈ 104.398 mg < 117.5 mg`).
- **Primary Regulatory Sources (accessed `2026-12-15`):**
  - [`21 CFR 101.9(c)(1),(2),(4),(6),(7)`](https://www.ecfr.gov/current/title-21/section-101.9) (rounding increments: calories `<5` -> `0`, `5..50` -> `5`, `>50` -> `10`; fat `<0.5` -> `0`, `0.5..5` -> `0.5`, `>5` -> `1`; fiber/protein `<0.5` -> `0`, `0.5..<1` -> `"< 1 g"` [or `1 g` for protein under label policy], `≥1` -> nearest `1 g`; sodium `<5` -> `0`, `5..140` -> `5`, `>140` -> `10`).
  - [`21 CFR 101.9(g)(2)–(7)`](https://www.ecfr.gov/current/title-21/section-101.9): enforcement compliance via 12-unit composite sample (`101.9(g)(2)`), Class I `100%` (`(g)(4)(i)`), Class II `80%` (`(g)(4)(ii)`), `120%` excess cap (`(g)(5)`), and **reasonable excesses/deficiencies under cGMP** (`(g)(6)`). Because `(g)(6)` explicitly allows reasonable deficiencies of calories/fat/sat fat/sodium and reasonable excesses of fiber/protein within cGMP, an ordinary rounding offset alone is **not** a per-se legal determination of misbranding; however, failing ordinary rounding means the frozen panel **cannot be presented as a representative rounded commercial Nutrition Facts label**.
- **Distinction of the 5 Questions:**
  1. *On permitted numerical grid?* Proved by `checkCpgLabelValid`.
  2. *Representative nutrient value rounds to declaration?* **NOT proved** currently (`120 mg` Na, `1 g` sat fat, `6 g` fiber fail).
  3. *Any admissible realization rounds to declaration?* False for `120 mg` Na (`maxNaBound < 104.4 mg`).
  4. *All admissible realizations satisfy `101.9(g)(4)-(5)` enforcement tolerances?* **Proved** by `checkCpgSlabOptimal` / `cpg_batch_sound`.
  5. *Sufficient evidence for commercial declaration?* **No** (AOAC 12-unit assay, digestibility, fiber eligibility, cholesterol, cGMP justification remain outside TCB).
- **Evaluation of Options A, B, and C:**
  - *Option A alone (docs only):* Preserves benchmarks cleanly but leaves no machine-checked distinction between enforcement tolerances and rounding honesty.
  - *Option B + Option A (Recommended & Approved):* Zero risk to existing 30 frozen rationals, cleanly separates Formulation Robustness, Enforcement Tolerances, and Representative Label Rounding (`checkCpgRepRounding`), and directly rejects `defaultCpgLabel` (`120 mg` Na / `1 g` sat fat / `6 g` fiber) and diagnostic `LcaseB1` (`declFiber = 0`) while positively verifying `repLabel = ⟨40, 120, 5/2, 1/2, 7, 4, 95⟩`.
  - *Option C (new optimization benchmark under rep-rounding):* Deferred to Track D (would introduce new LP/oracle targets outside Phase 7 minimal remediation scope).

### 4.3 Remaining Findings (`P7-03` through `P7-09`, `P7-G01`)
- **Primary FDA Sources (`2026-12-15`):** [`21 CFR 101.12`](https://www.ecfr.gov/current/title-21/section-101.12) (`40 g` grain-bar RACC), [`21 CFR 101.13(h)`](https://www.ecfr.gov/current/title-21/section-101.13) (`13 g` fat / `4 g` sat fat / `60 mg` chol / `480 mg` Na), [`21 CFR 101.54`](https://www.ecfr.gov/current/title-21/section-101.54) (`(b)` High ≥20% DV, `(d)(1)` fiber fat disclosure), [`21 CFR 101.61`](https://www.ecfr.gov/current/title-21/section-101.61) (`(b)(4)` Low Sodium + RACC ≤30 g rule), [`21 CFR 101.62`](https://www.ecfr.gov/current/title-21/section-101.62) (`(b)(2)` Low Fat + RACC ≤30 g rule), [FDA *Questions and Answers on Dietary Fiber*](https://www.fda.gov/food/nutrition-food-labeling-and-critical-foods/questions-and-answers-dietary-fiber) (enforcement discretion on inulin/inulin-type fructans and mixed plant cell wall fibers), [FDA *Food Labeling Guide* Appendix H](https://www.fda.gov/regulatory-information/search-fda-guidance-documents/guidance-industry-food-labeling-guide) (`< 1 g` / half-up rounding rules).
- **Three-Tier + Frozen Benchmark Binding Matrix (`P7-09`):**

| Property | `evaluateFrozenCpgBenchmark` (LP Blend Tier) | Tier 1: Generic (`evaluateCpgBatch`) | Tier 2: Designated (`evaluateDesignatedCpgBatch`) | Tier 3: Frozen (`evaluateFrozenCpgBatchSheet`) |
| :--- | :---: | :---: | :---: | :---: |
| Default regulatory & house limits | **Yes** (`defaultCpgLimits`) | Caller | **Yes** (`defaultCpgLimits`) | **Yes** (`Lcpg = defaultCpgLimits`) |
| Exact Nutrition Facts panel (`defaultCpgLabel`) | **Yes** | Caller | **Yes** | **Yes** |
| Canonical 7 ingredient roles | No | No | **Yes** (`canonicalCpgRoles`) | **Yes** |
| Canonical ingredient slot order | No | No | **Yes** (by role) | **Yes** (`bars7` exact) |
| Canonical ingredient identity (CSV snapshot) | No | No | No | **Yes** (`bars7` / `FROZEN_CPG_INGREDIENTS`) |
| Exact COA & sodium intervals | No | Caller | Caller | **Yes** (`bars7`) |
| Exact ingredient costs | No | Caller | Caller | **Yes** (`bars7`) |
| Nominal nutrient values (`nomsCpg`) | No *(separate in PoR)* | No | No | No *(PoR binds `nomsCpg` separately)* |
| Batch mass (`500 kg`) | N/A | Caller | **Yes** (`500`) | **Yes** (`500`) |
| Device tolerances (`DEFAULT_CPG_TAUS`) | N/A | Caller | **Yes** | **Yes** |
| `0.1 kg` discrete batch grid | No *(continuous)* | No | **Yes** (`gridDen = 10`) | **Yes** (`gridDen = 10`) |
| Exact equality to `[290.3, ...]` `cpgBatchSheet` | No | No | No *(any valid sheet)* | **No *(any valid `0.1 kg` sheet over `bars7`)*** |

---

## 5. Mathematical Soundness Assessment & Remaining Trusted Assumptions

- **Verified Sound:** Constructive `SlabBox 7` non-emptiness (`exists_inSlab`), mass conservation `∑ c + na ≤ 1` (`cpgMassConservation` under `sodium.hi ≤ residual.lo`), universal `slabUpper/slabLower` dual soundness for nonuniform `k = [9,9,4,4,2,0,0]`, weak duality + `ε = 0` optimality, Farkas infeasibility, `MassBox` ratio clearing with `∑ (M - Bτ) > 0`, exact-domain `x_j ≥ τ_j`, and 4-valued verdicts. Note: `600` random + `42` benchmark extrema checks give overwhelming empirical confirmation that `slabUpper 7` is exact on `SlabBox 7`, but do not replace a universal attainment theorem (deferred to Track D).
- **Remaining Trusted Assumptions (outside kernel proof):** COA honesty & ingredient provenance; FDA physiological-effect eligibility for added fibers (`chicory_inulin`, `oat_hull_fiber`); intrinsic-only protein + PDCAAS ≥ 20%; no unmodeled sugar alcohols (`2 kcal/g` soluble fiber / `4 kcal/g` availCarb); cholesterol `≤ 60 mg/serving`; 12-unit AOAC composite analytical variance (`101.9(g)(2)`); zero bake/extrusion shrink (`Y = 1`); physical scale calibration inside `±Bτ`; homogeneous mixing; individual bar checkweighing (NIST Handbook 133); representative nutrition label justification (`checkCpgRepRounding` adds the exact-arithmetic check against representative values).

---

## 6. Deferred Research Items (Track D — Do Not Implement Now)
1. Universal signed-Lagrangian attainment theorem (`slabUpper` achieves exact box-slab optimum over all `k : Nat → Rat`).
2. Joint optimization of formulation weights and `21 CFR 101.9(c)` rounded Nutrition Facts declarations (Option C truthful-label MILP/LP benchmark + inverse rounding intervals).
3. Independent RACC vs labeled serving model including `≤ 30 g` small-RACC per-50 g claim conditions (`21 CFR 101.61(b)(4)`, `101.62(b)(2)`).
4. PDCAAS protein-quality bounds (`101.9(c)(7)`), cholesterol/trans-fat/added-sugar expansion, 12-unit AOAC composite variance, operational guardbands, and individual bar weight variability.

---

## 7. Phase 7 Closure Conditions
Phase 7 may close only after Gemini audits Claude's remediation commit and verifies:
1. Track A (`P7-01`, `P7-G02`, `P7-04`, `P7-G01`, `P7-05`), Track B (`P7-02a`, `P7-02b`, `P7-03`, `P7-06`), and Track C (`P7-07a`, `P7-07b`, `P7-08`, `P7-09`) acceptance criteria all pass.
2. All 30 frozen benchmarks (12 meat + 8 dairy + 10 CPG) remain intact; all 5 witness files regenerate deterministically (canonical SHA-256 unchanged for Phases 1–6; `Phase7Witnesses.lean` numeric constants/theorems preserved).
3. `lake build` (`0` warnings), `AxiomAudit.lean` (standard axioms only), `Phase5Attack.lean` (exit `0`), `Phase6Attack.lean` (exit `1`), `Phase7Attack.lean` (exit `0`, Lean mathematical truths intact while Python exploits are all blocked in tests), and `unittest` (`0` skips in SciPy `1.7.1`) all pass cleanly.
