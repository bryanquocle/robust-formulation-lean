# Phase 6 Gate 3 — Independent Adjudication Report

**Date:** 2026-12-14
**Auditor Role:** Independent mathematical auditor, FDA dairy regulatory reviewer, and repository integration lead (Gemini)
**Repository / Branch:** `C:\Users\bryan\dev\robust-formulation-lean` (`main`, local, unpushed)
**Implementation Baseline:** `c13829253cd6b256073bfa43b3bfe9a0b9c86599` (`c138292`)
**Adversarial Audit Commit Reviewed:** `1c653d1fb2c386e21454821df9987fecc164fac6` (`1c653d1`)

---

## 1. Executive Assessment & Baseline Reproduction

All baseline build, theorem, test, replay, and exact-arithmetic checks were independently reproduced on commit `1c653d1`:
- **Git & Tree:** Clean working tree on `main`; `HEAD` = `1c653d1fb2c386e21454821df9987fecc164fac6`, `HEAD~1` = `c13829253cd6b256073bfa43b3bfe9a0b9c86599`.
- **`lake build`:** Exit `0` (`44 jobs`, `0` errors, `0` warnings).
- **`AxiomAudit.lean`:** `443` audited theorems (`301` Phase 1–5 + `142` Phase 6), using standard axioms only (`0` `sorryAx`, `0` `ofReduceBool`, `0` `native_decide`, `0` `trustCompiler`).
- **`lake env lean audits/phase-6/Phase6Attack.lean`:** Exit `0` (`ATTACK_EXIT=0`).
- **`python -m unittest python/test_solve_and_emit.py`:** `80/80 OK` (`0` skips, `5.642s`, conda SciPy `1.7.1`).
- **Complete Python Replay (`Phase6-Handoff.md` lines 86–160):** All 7 audit replays reproduced and **500/500** exact equality-slab vertex comparisons passed (random `seed 613`). *Important caveat:* finite empirical sampling (`500/500`) confirms consistency with the dual bound formula on test cases and does **not** constitute a formal Lean completeness proof of universal attainment.
- **Exact Arithmetic Verified:**
  - `P6-01` swapped-cream adverse milkfat realizations: `648971/20000000 = 3.244855%` and `648701/20000000 = 3.243505%` (`< 3.25%`).
  - `P6-03` risky `[9386, 583, 5, 26, 0]` adverse milkfat on `caseBLot`: `649933/20000000 = 3.249665%` (`< 3.25%`).
  - `P6-05` silo sheet worst-case milkfat margin: `(650001/20000000 - 13/400) * 10000 = 1/2000 kg = 0.5 g`.
  - `P6-05` `2 g` beyond-tolerance cream underdelivery (`2.998 kg`): `8124993/249999950 ≈ 3.249998% < 3.25%`.
  - `P6-04` reduced-context test (`prec=4`): modifying `raw_milk` `fat_nom` from `0.0370` to `0.0371` (`+10^-4`) passes `Decimal` summation as `1.000` despite `Fraction` nominal sum `10001/10000 ≠ 1`.

### Soundness, Optimality & Closure Verdict
- **Lean Soundness, Feasibility & Optimality:** **COMPLETELY INTACT.** Zero counterexample to any proved theorem in `SlabCore`, `Checker`, or `DairyStandardization` was found.
- **Frozen Benchmarks:** **COMPLETELY DEFENSIBLE AND PRESERVED.** All 8 Phase 6 benchmarks and all 12 Phase 1–5 benchmarks remain mathematically valid under their stated physical hypotheses.
- **Phase 6 Closure Status:** **Phase 6 MUST REMAIN OPEN pending remediation** due to four blocking contract, ingestion, and preflight parity defects (**`P6-01`**, **`P6-02a`**, **`P6-03` / `P6-G01`**, and **`P6-04` / `P6-G02`**).

---

## 2. Authoritative Regulatory References (Accessed `2026-12-14`)

- **21 CFR 131.110 — Milk:** Requires finished packaged beverage milk to contain `≥ 3.25%` (`3 1/4%`) milkfat and `≥ 8.25%` (`8 1/4%`) milk solids not fat (MSNF); permits adjustment via separating milkfat or adding cream, concentrated milk, dry whole milk, skim milk, concentrated skim milk, or nonfat dry milk (`131.110(a)`); excludes pasteurization (`131.110(a)`), vitamin A/D carriers (`131.110(b)`), characterizing flavorings (`131.110(c)`), AOAC test methods (`131.110(d)`), and labeling (`131.110(e)`).
  Sources: [eCFR 21 CFR 131.110](https://www.ecfr.gov/current/title-21/chapter-I/subchapter-B/part-131/subpart-B/section-131.110), [Cornell LII 21 CFR 131.110](https://www.law.cornell.edu/cfr/text/21/131.110).
- **21 CFR 131.125(a) — Nonfat dry milk:** Obtained by removing water only from pasteurized skim milk; contains **not more than 5% by weight of moisture** (`≤ 1/20`), and not more than `1.5%` milkfat (unless labeled `"Contains __% milkfat"`).
  Sources: [eCFR 21 CFR 131.125](https://www.ecfr.gov/current/title-21/chapter-I/subchapter-B/part-131/subpart-B/section-131.125), [Cornell LII 21 CFR 131.125](https://www.law.cornell.edu/cfr/text/21/131.125).
- **21 CFR 131.150(a) — Heavy cream:** Cream containing **not less than 36% milkfat**, pasteurized/ultrapasteurized. (Checked against `cream_40` `[39%, 41%]`—no inconsistency.)
  Sources: [eCFR 21 CFR 131.150](https://www.ecfr.gov/current/title-21/chapter-I/subchapter-B/part-131/subpart-B/section-131.150), [Cornell LII 21 CFR 131.150](https://www.law.cornell.edu/cfr/text/21/131.150).

---

## 3. Complete Disposition Matrix

| ID | ChatGPT Severity | Independent Severity | Disposition | Blocks Closure | Scope / Summary |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **P6-01** | High | **High** | **ACCEPT — BLOCKING** | **Yes** | Bind `evaluateDesignatedDairyBatch` to `defaultDairyLimits`, canonical 5 roles, distinct trimmed names, `1 kg` grid, and `m[4]=0`; add `evaluateFrozenDairySiloSheet` in `Phase6Witnesses.lean` |
| **P6-02a** | High | **High** | **ACCEPT — BLOCKING** | **Yes** | Enforce `s.role in DAIRY_ROLES` in Python `dairy_line_valid` |
| **P6-02b** | High | **Medium** | **ACCEPT — NONBLOCKING** | No | Enforce `21 CFR 131.125(a)` dry-powder `water.hi ≤ 1/20` on `.nfdm`/`.dryWholeMilk`; document supplier identity/origin TCB |
| **P6-03** | High | **High** | **ACCEPT — BLOCKING** | **Yes** | Replace mutable `DEFAULT_DAIRY_TAUS` with immutable `tuple` |
| **P6-G01** | *(new)* | **Medium–High** | **ACCEPT — BLOCKING** | **Yes** | Freeze all remaining mutable Phase 6 module constants (`SILO_SHEET`, `CASE_D_DAIRY`, `DAIRY_K`, `DAIRY_ROLES`) |
| **P6-04** | Medium | **Medium–High** | **ACCEPT — BLOCKING** | **Yes** | Use exact `Fraction` sums (zero `Decimal` arithmetic) in `validate_dairy_csv` |
| **P6-G02** | *(new)* | **Medium** | **ACCEPT — BLOCKING** | **Yes** | Eliminated simultaneously by P6-04 exact `Fraction` fix (`prec=4` `0.0371` bypass) |
| **P6-05a** | Medium | **Medium** | **ACCEPT — NONBLOCKING** | No | Enforce `masses[4] == 0` under closed-chute designation; positive powder dosing uses generic API + positive `τ_4` |
| **P6-05b** | Medium | **Low–Medium** | **ACCEPT — DOCUMENTATION** *(calibration/guardbands deferred)* | No | Document `0.5 g` fat margin, grid vs delivery calibration, and silo vs packaged assay; preserve `58567/125000` |
| **P6-06** | Low | **Low** | **ACCEPT — DOCUMENTATION** | No | Fix `DECISIONS.md` Case B attribution (nominal `1847203/61068000` vs slab `13/400`) & sync `SPEC.md §9.3` row 2 shift note |
| **P6-07** | Medium | **Medium** | **ACCEPT — NONBLOCKING** | No | Lossless `lean_str` escaping + clean CSV identifier validation + trimmed duplicate consistency |

---

## 4. Detailed Finding-by-Finding Adjudication

### P6-01 — Designated Stream Ordering, Meter Assignment, Substitutes & Unbound Limits
1. **Reproduction:** Confirmed in `Phase6Attack.lean:7–36, 56–58, 122–127` and Python replay lines 103–110. Permuted `[raw, skim, powder, conc, cream]` with `[9280, 667, 0, 40, 13]` kg and `[9206, 747, 10, 18, 19]` kg both pass `evaluateDesignatedDairyBatch` while canonical order fails row 5 and permits mass-closed realizations with `3.244855%` and `3.243505%` milkfat. Duplicate `skim` in slot 5, `"raw_milk "` trailing-space alias, and caller-relaxed `3.20%` fat / `11.90%` TS limits also return `.verified`.
2. **File/Line Refs:** `SPEC.md:175, 185`; `audits/phase-6/Phase6-Spec-and-Handoff.md:58`; `DairyStandardization.lean:378–388, 815–820, 1035–1082`; `Phase6Witnesses.lean:18–29, 48–52, 122–145`; `python/solve_and_emit.py:2172–2178`; `python/test_solve_and_emit.py:725–729`.
3. **Root Cause:** `checkDesignatedDairyBatch` bound `scale.batchMassKg = 10000`, `scale.taus = defaultDairyScale.taus`, `ss.length = 5`, and `checkDairyOnGrid 1`, leaving `lim`, per-position stream roles, duplicate/padded names, and closed-chute mass (`m[4] = 0`) unconstrained.
4. **Significance:** Positional tolerances without stream-role alignment silently swap calibrated meter assignments; free caller limits allow relaxed specs to carry a `.verified` designated verdict.
5. **Impact:** **Certificate/benchmark identity & physical meter binding.** Generic theorem soundness is unaffected.
6. **Severity:** **High**.
7. **Disposition & Rationale:** **`ACCEPT — BLOCKING`**. Cleanly separate three contract tiers while maintaining strictly acyclic imports (`DairyStandardization.lean` must NOT import `Phase6Witnesses.lean`):
   - **Tier 1 (`evaluateDairyBatch`):** Generic fractional batch checker for custom limits, custom scales, and legitimate split lots.
   - **Tier 2 (`evaluateDesignatedDairyBatch`):** Binds the designated physical equipment profile cleanly without witness imports: `lim = defaultDairyLimits`, `scale = defaultDairyScale`, canonical ordered roles `[.rawMilk, .skimMilk, .cream, .condensedSkim, .nfdm]`, distinct non-empty trimmed stream names (`s.name.trim`), `1 kg` integer grid, and closed unused NFDM chute (`Vec.ofList masses 4 = 0`). Note: canonical distinct roles already block duplicate skim in slot 5 cleanly!
   - **Tier 3 (`evaluateFrozenDairySiloSheet` in `Phase6Witnesses.lean` + Python `check_frozen_dairy_silo_sheet`):** Binds the exact frozen benchmark instance (`Ldairy`, `streams5`, `defaultDairyScale`, `1 kg` grid, `m[4] = 0`).
8. **Remediation:** Tracks A & B.
9. **Regressions:** `permuted` `[9280,667,0,40,13]` and `[9206,747,10,18,19]`, duplicate `skim` in slot 5, `"raw_milk "` trailing-space alias, relaxed limits (`3.20%` fat / `11.90%` TS) all return `.invalid` / `False` on `evaluateDesignatedDairyBatch`, while generic `evaluateDairyBatch` preserves valid custom runs and `siloSheet` passes all three tiers.
10. **Benchmark/Theorem Impact:** Strictly additive/tightening on designated checkers; `siloSheet` (`58567/125000`) and all 8 Phase 6 benchmarks remain `.verified` and unchanged.

### P6-02 — Unknown Python Roles (`P6-02a`) & Physically Impossible Metadata (`P6-02b`)
- **P6-02a (`"addedWater"` unknown string in Python):**
  1. **Reproduction:** Confirmed in replay lines 111–115 (`role = "addedWater"` passes `dairy_line_valid` and `check_designated_dairy_batch` for `[9387, 562, 5, 36, 10]`).
  2. **Refs:** `python/solve_and_emit.py:1908–1910, 2062–2066, 2087–2097, 2100–2106, 2137–2146`.
  3. **Root Cause:** `dairy_line_valid` omitted `s.role in DAIRY_ROLES`, letting unrecognized role strings map to zero on every role indicator. Lean's `DairyRole` inductive prevents this structurally.
  4. **Significance:** Covert pure-water adulteration bypasses Row 2 in Python programmatic calls.
  5. **Impact:** **Input validation parity & regulatory adulteration prevention (`21 CFR 131.110(a)`).**
  6. **Severity:** **High**.
  7. **Disposition:** **`ACCEPT — BLOCKING`**. Add `s.role in DAIRY_ROLES` to `dairy_line_valid`.
  8. **Remediation:** Track A.
  9. **Regressions:** Reject `role = "addedWater"` and `role = "whey"` in `dairy_line_valid`, `check_dairy_batch`, `build_dairy_lp`, and `build_dairy_scale_lp`.
  10. **Impact:** Zero impact on Lean theorems or benchmarks.
- **P6-02b (`100%` water tagged as `.nfdm`):**
  1. **Reproduction:** Confirmed in `Phase6Attack.lean:38–46` and replay lines 113–115 (`wetPowder` with `role = .nfdm` and `water = [1, 1]` passes both checkers).
  2. **Refs:** `DairyStandardization.lean:28–45, 374–376`; `21 CFR 131.125(a)`.
  3. **Root Cause:** Lean checked `[0, 1]` bounds and closure without checking the `21 CFR 131.125(a)` dry-powder moisture limit (`≤ 5%`).
  4. **Significance:** Under FDA `21 CFR 131.125(a)`, nonfat dry milk cannot exceed `5%` moisture (`water.hi ≤ 1/20`); pure water cannot masquerade as `.nfdm` or `.dryWholeMilk`. Conversely, physical stream origin, pasture/plant authentication, and supplier COA honesty remain explicitly trusted inputs (TCB) rather than inventing unstated non-CFR ceilings for cream (`131.150(a)` specifies `≥ 36%` milkfat) or condensed skim.
  5. **Impact:** **Regulatory metadata sanity & TCB boundary clarity.**
  6. **Severity:** **Medium**.
  7. **Disposition:** **`ACCEPT — NONBLOCKING`**. Add `checkDairyRolePlausible` (`water.hi ≤ 1/20` for `.nfdm` and `.dryWholeMilk`) in Lean & Python `dairy_role_plausible`; document supplier origin/provenance as trusted TCB. Note that `streams5` has `nfdm.water = [3/100, 1/25]` (`4% ≤ 5%`), so it passes cleanly.
  8. **Remediation:** Track B & Track C.
  9. **Regressions:** `wetPowder` (`role = .nfdm, water = [1, 1]`) and a `6%` moisture `.nfdm` stream return `.invalid` / `False`; valid Case D (`role = .addedWater`) still fails rows `[2, 3, 4]`.
  10. **Impact:** Preserves `streams5`, `siloSheet`, and Case D unchanged.

### P6-03 — Mutable `DEFAULT_DAIRY_TAUS` & `P6-G01` Remaining Mutable Phase 6 Constants
1. **Reproduction:** Confirmed in replay lines 116–122 (`T[:] = [F(0)]*5` causes `check_designated_dairy_batch(L, S, [9386, 583, 5, 26, 0])` to return `True`; Lean rejects `zero` on designation and returns `.indeterminate` on default). Full constant scan independently found **four additional mutable Phase 6 constants (`P6-G01`)**: `SILO_SHEET` (`list`), `CASE_D_DAIRY` (`list`), `DAIRY_K` (`dict` of `list`s), and `DAIRY_ROLES` (`dict`). (Historical Phase 5 mutable lists `DEFAULT_TAUS`, `BATCH_5B1`, `BATCH_5B2` remain frozen untouched per repository governance and are logged separately.)
2. **Refs:** `python/solve_and_emit.py:1908–1910, 1945–1956, 2031–2033, 2149–2178`; `Phase6Attack.lean:48–58`.
3. **Root Cause:** Storing canonical shared profiles as bare Python `list` and `dict` objects rather than `tuple` and `types.MappingProxyType`. Unlike malicious arbitrary code patching, shared-object mutation is an everyday accidental hazard when callers run what-if modifications in the same Python process.
4. **Significance:** An in-place slice edit silently drops Coriolis protection on all subsequent `DEFAULT_DAIRY_TAUS` checks and admits `649933/20000000 = 3.249665%` milkfat (`< 3.25%`).
5. **Impact:** **In-process state integrity & metering protection.**
6. **Severity:** **High** (`P6-03`), **Medium–High** (`P6-G01`).
7. **Disposition:** **`ACCEPT — BLOCKING`**. Freeze `DEFAULT_DAIRY_TAUS`, `SILO_SHEET`, `CASE_D_DAIRY` as `tuple[Fraction, ...]` and `DAIRY_ROLES` / `DAIRY_K` (with `tuple` values) in `types.MappingProxyType` + defensive `list(...)` / `tuple(...)` conversions inside helpers.
8. **Remediation:** Track A.
9. **Regressions:** Attempted item/slice mutation on all 5 constants raises `TypeError`, explicit zero tolerances fail `check_designated_dairy_batch`, and `risky = [9386, 583, 5, 26, 0]` stays rejected after repeated what-if runs.
10. **Impact:** None on Lean or benchmarks.

### P6-04 — Decimal Context Rounding & `P6-G02` Reduced Precision Erasure
1. **Reproduction:** Confirmed in `Phase6Attack.lean:60–69`, replay lines 123–133 (`+10^-31` erased under 28-digit `Decimal`), and independent reduced-precision probe `ctx.prec = 4` (`0.0371` `+10^-4` closure typo erased to `1.000`).
2. **Refs:** `SPEC.md:176`; `audits/phase-6/Phase6-Spec-and-Handoff.md:94`; `python/solve_and_emit.py:1995–2010, 2016–2023`; `DairyStandardization.lean:98, 374–376`.
3. **Root Cause:** `validate_dairy_csv` summed `Decimal` objects directly using ambient `decimal.getcontext().prec` before `Fraction(...)` conversion in `load_dairy_streams`.
4. **Significance:** Breaks the exact-arithmetic CSV contract and makes validation sensitive to global Python thread/process state.
5. **Impact:** **Exact rational ingestion & Python–Lean consistency.**
6. **Severity:** **Medium–High** (`P6-04`), **Medium** (`P6-G02`).
7. **Disposition:** **`ACCEPT — BLOCKING`**. Convert every parsed finite decimal immediately via `Fraction(parse_decimal(...))` inside `validate_dairy_csv` so **all** bounds (`0 <= lo <= nom <= hi <= 1`), cost (`>= 0`), nominal closure (`sum == 1`), and slab non-emptiness (`sum(lo) <= 1 <= sum(hi)`) execute in exact rational arithmetic independent of `Decimal` context.
8. **Remediation:** Track A.
9. **Regressions:** Reject `+10^-31`, `-10^-31`, empty `10^-31` point slab, and `0.0371` at `Decimal prec = 4`, `28`, and `50`; preserve valid singleton (`touch`) and single-corner slabs.
10. **Impact:** Zero change to `data/dairy_streams.csv` or emitted certificates.

### P6-05 — Closed NFDM Chute (`P6-05a`) & `0.5 g` Milkfat Margin (`P6-05b`)
- **P6-05a (Closed NFDM chute `τ_4 = 0` allows `1 kg` NFDM):**
  1. **Reproduction:** Confirmed in `Phase6Attack.lean:71–76, 117–120` and replay lines 134–135 (`[9387, 582, 5, 25, 1]` passes `evaluateDesignatedDairyBatch`, yet `+1 kg` NFDM error fails rows `[5, 6, 8]`).
  2. **Refs:** `DairyStandardization.lean:813–815, 1045–1056`; `python/solve_and_emit.py:1945–1946, 2172–2178`.
  3. **Root Cause:** `τ_4 = 0` was physically justified only because the NFDM powder chute is closed (`M_4 = 0`); the designated checker enforced `τ_4 = 0` without enforcing `M_4 = 0`.
  4. **Significance:** Positive powder dosing on a real plant chute has non-zero weighing error.
  5. **Disposition & Severity:** **`ACCEPT — NONBLOCKING`** | **Medium**. Enforce `Vec.ofList masses 4 = 0` inside `checkDesignatedDairyBatch` / `evaluateDesignatedDairyBatch` and `check_designated_dairy_batch`; positive NFDM batches must call generic `evaluateDairyBatch` with a positive `τ_4` `DairyScaleSpec`. Preserves `siloSheet` (`[9387, 582, 5, 26, 0]`) unchanged.
- **P6-05b (`0.5 g` worst-case milkfat margin & `2 g` cream beyond-box sensitivity):**
  1. **Reproduction:** Confirmed in `Phase6Attack.lean:78–81` (`fat low = 650001/20000000`, margin `0.5 g / 10,000 kg`; `cream = 2.998 kg` yields `8124993/249999950 ≈ 3.249998% < 3.25%`).
  2. **Refs:** `SPEC.md:184–185`; `Phase6Witnesses.lean:116–144`; `Phase6Attack.lean:78–81`.
  3. **Significance:** Explicitly separates: mathematical robustness inside `[M_j - Bτ_j, M_j + Bτ_j]`, external sensitivity outside the box, `1 kg` setpoint grid vs. physical flow-meter calibration, density/process variance, silo composition vs. finished packaged AOAC assays (`21 CFR 131.110(a),(d)`).
  4. **Disposition & Severity:** **`ACCEPT — DOCUMENTATION`** (Metrological calibration & guardband optimization deferred to **Track D**). **Low–Medium**. Keep frozen `58567/125000` and `3.25%` untouched; add `0.5 g` margin note to `LEAN_TEMPLATE_P6` comments and regress controls in `Phase6Regressions.lean`.

### P6-06 — Decision-Log Case B Error & Spec Row-2 Shift Drift
1. **Reproduction:** Confirmed in `Phase6Attack.lean:83–91` and replay line 137 (`dRealSum dairyFatK slabBlend caseBLot = 13/400` exact, whereas `nominalCert` drops to `1847203/61068000 ≈ 3.0248%`; `(buildDairyScaleLP Ldairy streams6 withWater.taus).b 2 = 1/10000`).
2. **Refs:** `DECISIONS.md:94` note 6; `SPEC.md:174–175, 186`; `DairyStandardization.lean:822–835`; `Phase6Witnesses.lean:148–160`.
3. **Root Cause:** `DECISIONS.md:94` note 6 wrote "the slab optimum then has fat `1847203/61068000`" instead of "the **nominal** optimum", while `SPEC.md §9.3` retained the original "rows 3–9 shift" wording after Claude rightly fixed row 2 to be shifted when `τ_water > 0`.
4. **Disposition & Severity:** **`ACCEPT — DOCUMENTATION`** | **Low**. Append the Case B correction to `DECISIONS.md` cleanly now (preserving historical line 94 untouched), and update the 2-line row-shift sentence in `SPEC.md §9.3` during Track C while keeping the sound shifted implementation untouched.

### P6-07 — CSV-to-Lean Identifier Serialization & Aliasing
1. **Reproduction:** Confirmed in `Phase6Attack.lean:110–114` and replay lines 138–140 (`raw\x5fmilk` passes CSV load, emits `raw"..."` into Lean, and Lean decodes `\x5f` to `_`, collapsing `"raw\x5fmilk"` into `"raw_milk"`).
2. **Refs:** `python/solve_and_emit.py:1985–1994, 2021–2023, 2188–2190`; `DairyStandardization.lean:378–384`.
3. **Root Cause:** `lean_dairy` interpolated `s.name` directly into double-quoted Lean string literals without escaping `\`/`"`/controls, and direct Lean APIs did not normalize trailing spaces (`"raw_milk "`).
4. **Significance:** Silently breaks traceability when external identifiers contain backslash escapes, quotes, or whitespace padding.
5. **Disposition & Severity:** **`ACCEPT — NONBLOCKING`** | **Medium**. Add BOTH a lossless `lean_str` Lean string serializer AND clean CSV identifier grammar (rejecting leading/trailing spaces, `\`, `"`, newlines, and control characters, plus post-trim collision rejection), along with trimmed non-empty identifier & duplicate checks in Lean (`s.name.trim`). Note: current `data/dairy_streams.csv` uses clean `[a-z0-9_]` names, so all witnesses and certificates remain unchanged.

---

## 5. Independent Mathematical Soundness Reassessment

Focused inspection of [SlabCore.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/RobustFormulation/SlabCore.lean) and [DairyStandardization.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/RobustFormulation/DairyStandardization.lean) across all 11 areas:
- **`SlabBox 3` non-emptiness & `exists_inSlab`:** Verified airtight (`∑ lo ≤ 1 ≤ ∑ hi` implies constructive `lo + θ (hi - lo)` witness).
- **Signed Lagrangian `slabUpper`/`slabLower` soundness:** Universal (`eval_le_slabUpper`, `slabLower_le_eval` hold for all `k` with zero coefficient assumptions). Exact attainment is proved on the concrete benchmark functional rows and checked empirically on 500 seeded random problems; general attainment is cleanly not assumed inside soundness proofs.
- **Endpoint vs. robust feasibility & Farkas/Weak Duality (`ε = 0`):** Bidirectional bridges (`dairySlabLP_feasible_endpoints` ↔ `dairySlabLP_of_endpoints`) and `checkDairySlabPoR` (`ε = 0`) are complete and uncompromised.
- **Coriolis ratio clearing & negative lower bounds:** `symMassBox_sum_pos` (`∑ τ < 1`, `∑ x = 1`) keeps denominators strictly positive; `0 ≤ μ_j` preserves soundness when `x_j < τ_j` (`P5-03` scope applies and is documented).
- **Four-valued verdict & continuous vs. grid distinction:** Continuous `2749464859/5868500000` vs. `1 kg` grid `58567/125000` cleanly distinguished; only `P6-01`, `P6-02a/b`, `P6-05a`, `P6-07` contract boundaries needed tightening.
- **Additional concrete findings recorded:** `P6-G01` (mutable `SILO_SHEET`, `CASE_D_DAIRY`, `DAIRY_K`, `DAIRY_ROLES`) and `P6-G02` (`Decimal` `prec=4` `0.0371` closure bypass).

---

## 6. Trusted Assumptions, Blockers, Deferred Research & Closure Criteria

- **Remaining Trusted Assumptions (Explicitly Out of TCB):** Honest calibrated COA bounds and supplier ingredient origin/provenance (`131.110` permitted dairy origins); pasteurization/ultrapasteurization, vitamins A/D, characterizing flavorings, AOAC laboratory methods, labeling (`21 CFR 131.110(a)–(e)`); real Coriolis calibration drift / density conversion outside the declared `±τ` box; downstream packaged-milk mixing/holding variation.
- **Release Blockers:** **`P6-01`**, **`P6-02a`**, **`P6-03` / `P6-G01`**, **`P6-04` / `P6-G02`**.
- **Deferred Research (Track D):** Guardband margin optimization for dairy (`P6-05b`), analytical lab assay uncertainty, Coriolis meter calibration models, physical process shrink/solids loss, and supplier/origin authentication (`P6-02b`).
- **Closure Conditions:** All Tracks A, B, and C implemented; `lake build` (`0` warnings/errors), `AxiomAudit.lean` (standard axioms only, `0` `sorryAx`), full Python suite (`0` skips on SciPy, byte-identical across all 4 witness files), verified attack rejection on all `P6-01..P6-07` exploits, clean frozen diffs, and independent Gemini closeout audit pass.
