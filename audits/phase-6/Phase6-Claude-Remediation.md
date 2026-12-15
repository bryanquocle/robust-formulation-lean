# Phase 6 Gate 3 — Claude Code Remediation Handoff

**Date:** 2026-12-14
**Adjudicator:** Gemini (`audits/phase-6/Phase6-Gemini-Adjudication.md`)
**Base Commit:** `1c653d1` (`1c653d1fb2c386e21454821df9987fecc164fac6`, parent `c138292`)
**Status:** Phase 6 remains **OPEN** pending **Track A (BLOCKING)**, **Track B**, and **Track C**. **Track D is DEFERRED** outside Phase 6.

---

## 1. Implementation Order (By Track & Priority)

1. **Track A — Blocking Correctness & Input-Integrity Fixes (`P6-01`, `P6-02a`, `P6-03`/`P6-G01`, `P6-04`/`P6-G02`)**
2. **Track B — Lean & Python Contract Hardening + Regressions (`P6-02b`, `P6-05a`, `P6-07`, `Phase6Gate3`)**
3. **Track C — Regulatory & Documentation Corrections (`P6-05b`, `P6-06`, `P6-02b` TCB)**
4. **Regenerate `Phase6Witnesses.lean` (`--emit-phase6`), Audit Axioms, Run All Tests & Replay Checks, Commit (Local Only)**

> Preserve `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, all Phase 1–5 modules/benchmarks, `data/*.csv`, and all `audits/` files untouched. `DairyStandardization.lean` MUST continue importing **only** `SlabCore` and `Checker` (no circular import of `Phase6Witnesses.lean`, no FSIS types).

---

## 2. Exact Track Specifications

### Track A — Blocking Fixes

#### Task A1 [`P6-01`, `P6-05a`]: Three-Tier Designated & Frozen Verification (`DairyStandardization.lean`, `Phase6Witnesses.lean`, `solve_and_emit.py`)
Preserve **Tier 1** (`checkDairyBatch` / `evaluateDairyBatch`) generically for custom limits, custom scales, and split lots. Strengthen **Tier 2** and add **Tier 3**:
- **Tier 2 (`RobustFormulation/DairyStandardization.lean` — zero witness imports):**
  - `def isDesignatedDairyLimits (lim : DairyLimits) : Bool`: compares every field of `lim` to `defaultDairyLimits` via `decide` (`lim.minFat = defaultDairyLimits.minFat && ...`).
  - `def isCanonicalDairyRoles : List DairyStream → Bool` checking `[s0.role, s1.role, s2.role, s3.role, s4.role] = [.rawMilk, .skimMilk, .cream, .condensedSkim, .nfdm]`.
  - `def checkDairyNamesTrimmedDistinct (ss : List DairyStream) : Bool`: every stream satisfies `s.name.trim != ""` and no two list positions share the same `s.name.trim` (use pairwise index/list check).
  - Update `checkDesignatedDairyBatch` to require:
    `isDesignatedDairyLimits lim && isDesignatedDairyScale scale && isCanonicalDairyRoles ss && checkDairyNamesTrimmedDistinct ss && checkDairyOnGrid 1 masses && decide (Vec.ofList masses 4 = 0) && checkDairyBatch lim ss scale masses`.
  - Update `evaluateDesignatedDairyBatch` to return **`.invalid`** whenever any designation precondition fails (`!checkDairyBatchInputsValid lim ss scale masses || !isDesignatedDairyLimits lim || !isDesignatedDairyScale scale || !isCanonicalDairyRoles ss || !checkDairyNamesTrimmedDistinct ss || !checkDairyOnGrid 1 masses || Vec.ofList masses 4 != 0`), else `.verified` if `checkDesignatedDairyBatch` else `.indeterminate`.
  - Update `checkDesignatedDairyBatch_sound` to expose `lim = defaultDairyLimits ∧ scale.batchMassKg = 10000 ∧ scale.taus = defaultDairyScale.taus ∧ isCanonicalDairyRoles ss = true ∧ checkDairyNamesTrimmedDistinct ss = true ∧ checkDairyOnGrid 1 masses = true ∧ Vec.ofList masses 4 = 0` alongside `DairySlabCompliant` (do not use `cases lim` blindly unless `DairyLimits` gets `DecidableEq`; deriving `DecidableEq` on `DairyLimits` and `DairyScaleSpec` cleanly makes field equality `lim = defaultDairyLimits` & `scale = defaultDairyScale` effortless!).
- **Tier 3 (`LEAN_TEMPLATE_P6` -> `Phase6Witnesses.lean` + Python):**
  - Emit exact frozen sheet checkers bound to `Ldairy`, `streams5`, `defaultDairyScale`, `1 kg` grid, and closed NFDM chute:
    ```lean
    def checkFrozenDairySiloSheet (masses : List Rat) : Bool :=
      decide (masses.length = 5) && checkDesignatedDairyBatch Ldairy streams5 defaultDairyScale masses

    def evaluateFrozenDairySiloSheet (masses : List Rat) : Verdict :=
      evaluateDesignatedDairyBatch Ldairy streams5 defaultDairyScale masses

    theorem frozen_silo_verified : evaluateFrozenDairySiloSheet siloSheet = .verified := by decide +kernel
    theorem checkFrozenDairySiloSheet_sound {masses : List Rat} ...
    theorem evaluateFrozenDairySiloSheet_verified_sound {masses : List Rat} ...
    ```
  - In Python `python/solve_and_emit.py`:
    - Update `check_designated_dairy_batch` to mirror all Tier 2 preconditions (`lim == DEFAULT_DAIRY_LIMITS`, canonical roles `("raw_milk", "skim_milk", "cream", "condensed_skim", "nfdm")`, distinct non-empty `s.name.strip()`, `1 kg` integer grid, `Fraction(masses[4]) == 0`, exact `DEFAULT_DAIRY_BATCH` & `DEFAULT_DAIRY_TAUS`).
    - Add `check_frozen_dairy_silo_sheet(masses) -> bool` checking `(lim, ss, scale) = (DEFAULT_DAIRY_LIMITS, load_dairy_streams(DAIRY_CSV), DEFAULT_DAIRY_TAUS)` (actually comparing against a fresh immutable snapshot or the canonical module `STREAMS_5` / `load_dairy_streams(DAIRY_CSV)`? Even better: pass the frozen `streams5` tuple/list into `check_frozen_dairy_silo_sheet(streams, masses)` or check `ss == tuple_frozen_streams5` — best: `check_frozen_dairy_silo_sheet(ss, masses)` checking `ss == list(STREAMS_5)` or loading/comparing canonical metadata `streams5` so no arbitrary substituted cream/milk intervals can impersonate the frozen benchmark!).

#### Task A2 [`P6-02a`]: Python Enum Domain Check (`python/solve_and_emit.py`)
- In `dairy_line_valid(s: DairyStream) -> bool` (`solve_and_emit.py:2062`), require **`s.role in DAIRY_ROLES`** first.
- This ensures `"addedWater"`, `"whey"`, or any invalid spelling fails `dairy_line_valid`, `require_dairy_streams` (`ValueError` on `build_dairy_lp` / `build_dairy_scale_lp`), `dairy_batch_inputs_valid`, `check_dairy_batch` (`False`), `dairy_batch_failures` (`ValueError`), and `check_designated_dairy_batch` (`False`).

#### Task A3 [`P6-03`, `P6-G01`]: Immutable Canonical Python Constants (`python/solve_and_emit.py`)
- Convert all mutable Phase 6 module constants in `python/solve_and_emit.py` (`1908–1956, 2031–2033`):
  - `DAIRY_ROLES = MappingProxyType({...})` (`from types import MappingProxyType`)
  - `DAIRY_K = MappingProxyType({"fat": (Fraction(1), Fraction(0), Fraction(0)), "msnf": (Fraction(0), Fraction(1), Fraction(0)), "ts": (Fraction(1), Fraction(1), Fraction(0))})`
  - `DEFAULT_DAIRY_TAUS = (Fraction(1, 1000), Fraction(1, 1000), Fraction(2, 10000), Fraction(2, 10000), Fraction(0))`
  - `SILO_SHEET = (Fraction(9387), Fraction(582), Fraction(5), Fraction(26), Fraction(0))`
  - `CASE_D_DAIRY = (Fraction(0), Fraction(0), Fraction(85, 1000), Fraction(0), Fraction(88, 1000), Fraction(827, 1000))`
- Update `dairy_batch_failures`, `check_dairy_batch`, `check_designated_dairy_batch`, `build_dairy_scale_lp`, and `run_pipeline_phase6` to accept tuples/lists defensively without mutating caller inputs. *(Leave frozen Phase 5 `DEFAULT_TAUS`, `BATCH_5B1`, `BATCH_5B2` untouched.)*

#### Task A4 [`P6-04`, `P6-G02`]: Context-Independent Exact Rational CSV Ingestion (`python/solve_and_emit.py`)
- In `validate_dairy_csv(csv_path)` (`1995–2010`), convert every parsed finite decimal via `Fraction(parse_decimal(...))` **before** checking any arithmetic condition:
  - Bound checks `0 <= lo <= nom <= hi <= 1`, `cost >= 0`, nominal closure `sum(v[1] for v in vals.values()) == 1`, and slab non-emptiness `sum(v[0] for v in vals.values()) <= 1 <= sum(v[2] for v in vals.values())` all run in exact `Fraction`.
  - Guarantee 100% invariance regardless of `decimal.getcontext().prec` (`4`, `28`, `50`, etc.).

---

### Track B — Contract Hardening & Regression Coverage

#### Task B1 [`P6-02b`, `P6-07`]: Compositional Role Plausibility, Trimmed Duplicates & Lossless Serialization
- **Lean (`DairyStandardization.lean`):**
  - Add `def checkDairyRolePlausible (s : DairyStream) : Bool := match s.role with | .nfdm | .dryWholeMilk => decide (s.water.hi ≤ 1/20) | _ => true` (`21 CFR 131.125(a)` `≤ 5%` moisture ceiling on dry milk powders; keeps non-CFR streams free of invented bounds).
  - Enforce `s.name.trim != ""` and `checkDairyRolePlausible s` inside `checkDairyLineValid`.
  - Update `checkDairyDuplicatesConsistent` (`383–384`) to compare `l1.1.name.trim != l2.1.name.trim || dairySameMeta l1.1 l2.1` so `"raw_milk"` and `"raw_milk "` cannot evade duplicate-metadata consistency!
  - Prove `defaultDairyScale_nfdm_zero` (`Vec.ofList defaultDairyScale.taus 4 = 0`) and `checkDairyBlendValid_nonempty` still compiles cleanly.
- **Python (`python/solve_and_emit.py`):**
  - Add `dairy_role_plausible(s: DairyStream) -> bool` (`s.water[1] <= Fraction(1, 20)` when `s.role in ("nfdm", "dry_whole_milk")`) and enforce it + `bool(s.name.strip())` in `dairy_line_valid`.
  - Update `dairy_duplicates_consistent` to compare `a.name.strip() != b.name.strip() or meta(a) == meta(b)`.
  - Add identifier validation in `validate_dairy_csv` (`1985–1992`): reject empty names, leading/trailing whitespace (`raw_name != raw_name.strip()`), quotes (`"`), backslashes (`\`), newlines/control chars (`any(ord(ch) < 32 or ord(ch) == 127 for ch in name)`), plus duplicate normalized/Unicode-NFC names (`unicodedata.normalize("NFC", name)`).
  - Add lossless Lean string escaping `lean_str(s: str) -> str` escaping `\`, `"`, `\n`, `\r`, `\t`, and other control characters (`< 0x20` or `>= 0x7f` via `\xHH`), and use `"..."` = `lean_str(s.name)` inside `lean_dairy` (`2189`) so arbitrary direct `DairyStream` names round-trip losslessly!

#### Task B2: Lean & Python Regression Tests (`Phase6Regressions.lean`, `AxiomAudit.lean`, `test_solve_and_emit.py`)
- **Lean (`Phase6Gate3` namespace in `Phase6Regressions.lean` + `AxiomAudit.lean`):**
  1. `P6-01` & `P6-05a` designated rejections (expect `.invalid`): permuted `[raw, skim, powder, conc, cream]` with `[9280,667,0,40,13]` and `[9206,747,10,18,19]`; duplicate `skim` in slot 5 `[9387,482,5,26,100]`; trailing-space alias `"raw_milk "`; caller-relaxed `relaxed` limits (`32/1000, 119/1000`); open chute `openChute := [9387,582,5,25,1]` on designated vs `.verified` under generic `oneKg`? Wait: on `oneKg` (`±1 kg` powder error), `[9387,582,5,25,1]` returns `.indeterminate` (`p605_open_onekg_indeterminate`), while positive control `frozen_silo_verified` / `evaluateFrozenDairySiloSheet siloSheet = .verified` passes!
  2. `P6-02b` dry-powder moisture bound: `wetPowder` (`role = .nfdm`, `water = [1, 1]`) and a `6%` moisture NFDM stream fail `checkDairyLineValid = false` and return `.invalid` under `evaluateFrozenDairyBenchmark` and `evaluateDairyBatch`. Case D (`role = .addedWater`) still fails rows `[2, 3, 4]`.
  3. `P6-05b` controls: exact `0.5 g` milkfat margin on `[9377, 592, 3, 28, 0]` (`650001/20000000 - 13/400 = 1/20000000`, `1/2000 kg` across `10,000 kg`) and `2 g` out-of-box sensitivity `beyond` (`8124993/249999950 < 13/400`).
  4. `P6-07` serialization / trimming controls: `asIntended := "raw\\x5fmilk"` ≠ `"raw_milk"`, duplicate trim clash (`"raw_milk "` with modified cost or conflicting role) fails `evaluateDairy` (`.invalid`), and `"raw\\x5fmilk"` stays distinct in `dairyBlendOf`.
- **Python (`Phase6Gate3` class in `python/test_solve_and_emit.py`):**
  1. `P6-01`: `check_designated_dairy_batch` returns `False` on permuted `[9280,667,0,40,13]` and `[9206,747,10,18,19]`, duplicate `skim` in slot 5, trailing-space `"raw_milk "` alias, relaxed limits (`3.20%` fat / `11.90%` TS), and `check_frozen_dairy_silo_sheet` rejects modified stream intervals while accepting `(S, SILO_SHEET)`.
  2. `P6-02a` & `P6-02b`: `"addedWater"` (unknown string) and `wetPowder` (`role = "nfdm"`, `water = [1, 1]`) return `False` on `dairy_line_valid`, `check_dairy_batch`, `check_designated_dairy_batch` and raise `ValueError` on `build_dairy_lp`, `build_dairy_scale_lp`, and `dairy_batch_failures`; valid Case D (`added_water`) still fails `[2, 3, 4]`.
  3. `P6-03` & `P6-G01`: assigning/slice-mutating `DEFAULT_DAIRY_TAUS`, `SILO_SHEET`, `CASE_D_DAIRY`, `DAIRY_K`, `DAIRY_ROLES` raises `TypeError`; explicit `[0]*5` fails `check_designated_dairy_batch`; repeated checks after caller copy mutations stay safe (`risky` remains `False`).
  4. `P6-04` & `P6-G02`: under `decimal.localcontext()` at `prec = 4`, `28`, and `50`, `+10^-31` nominal, `-10^-31` nominal, empty `10^-31` point slab, and `prec = 4` `0.0371` (`sum = 10001/10000`) ALL raise `ValueError` in `validate_dairy_csv`; singleton (`touch`) and single-corner valid slabs still pass!
  5. `P6-05a`: `openChute` `[9387, 582, 5, 25, 1]` returns `False` on `check_designated_dairy_batch` / `check_frozen_dairy_silo_sheet` and fails `[5, 6, 8]` with `1 kg` powder tolerance (`1/10000`).
  6. `P6-07`: `validate_dairy_csv` rejects `raw\x5fmilk`, `"`, leading/trailing whitespace, embedded newline/control char, and NFC collisions; `lean_dairy` round-trips backslashes and quotes cleanly (`r'"raw\\x5fmilk"'`).
  7. Byte-identical regeneration across **all four** witness files (`Witnesses.lean`, `Phase4Witnesses.lean`, `Phase5Witnesses.lean`, `Phase6Witnesses.lean`).

---

### Track C — Regulatory & Documentation Corrections (`P6-05b`, `P6-06`, `P6-02b` TCB)

1. **`SPEC.md §9.3` (2-line sync — `P6-06`):** Update row-shifting description to match the sound implementation: rows `0–1` unshifted, rows `2–9` shifted by `∑ |a_{ij} - rhs_i| τ_j` (explicitly noting Row 2 shift is `0` on `dairy_streams.csv` because no `addedWater` stream is present, and `1/10000` when `addedWater` has `τ = 1/10000`).
2. **`DairyStandardization.lean` docstrings:** Explicitly note supplier stream identity/origin (`21 CFR 131.110(a)`), analytical lab variance (`131.110(d)`), and `1 kg` setpoint grid vs. real flow-meter delivery accuracy/density (`P6-05b`) are external TCB assumptions.
3. **`LEAN_TEMPLATE_P6` -> regenerate `Phase6Witnesses.lean` (`P6-05b`, `P6-02b`):** Keep every theorem signature and benchmark value identical; add `0.5 g` milkfat margin disclosure on `silo_sound`, clarify silo composition vs. finished packaged-milk compliance (`21 CFR 131.110(a),(d)`), and state trusted ingredient origin/identity boundary alongside the added `checkFrozenDairySiloSheet` / `evaluateFrozenDairySiloSheet` wrappers.

---

### Track D — Deferred Research (Do Not Implement in Phase 6)
- Dairy operational guardband margin optimization (`MarginSpec` for dairy).
- Physical flow-meter calibration models, density/temperature drift, process shrink/losses.
- Analytical assay uncertainty and supplier/origin authentication beyond metadata plausibility.

---

## 3. Preserved Benchmarks, Allowed Files & Verification Criteria

- **Benchmarks Preserved Byte-for-Byte:** All 12 Phase 1–5 rationals + all 8 Phase 6 rationals (`115159/254450`, `36637127/75256000`, `7153/15300`, `13118225223/382977784000`, `1162963/77861700`, `222418751/11514168000`, `2749464859/5868500000`, `58567/125000`), `siloSheet`, Case B (`1847203/61068000` vs `13/400`), Case C Farkas, Case D `[2, 3, 4]`, tight TS.
- **May Modify:** `RobustFormulation/DairyStandardization.lean`, `RobustFormulation/Phase6Witnesses.lean` (via `--emit-phase6`), `RobustFormulation/Phase6Regressions.lean`, `RobustFormulation/AxiomAudit.lean`, `SPEC.md` (§9.3 2-line sync only), `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, `STATE.md`, `DECISIONS.md`.
- **Must Preserve Untouched:** `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, all Phase 1–5 modules/CSVs, `data/dairy_streams.csv`, and all `audits/` files (including `Phase6Attack.lean`).
- **Verification Commands:**
  1. `lake build` → exit `0`, `0` warnings/errors, `0` `sorry` / `admit` / `native_decide` / `ofReduceBool`.
  2. `lake env lean RobustFormulation/AxiomAudit.lean` → exit `0`, standard axioms only, `0` `sorryAx`.
  3. `python -m unittest python/test_solve_and_emit.py` (conda-activated SciPy) → `0` failures, `0` skips, byte-identical across all 4 witness files.
  4. **Replay expectations:**
     - `lake env lean audits/phase-6/Phase6Attack.lean` is expected to fail ONLY on the intentionally defeated `P6-01`, `P6-02b`, and `P6-05a` designation/plausibility lines (`26, 33, 34, 43, 44, 57, 76, 114, 123`); document the exact failing lines in `DECISIONS.md`.
     - Re-running the Python replay script from `Phase6-Handoff.md` lines 86–140 MUST FAIL on the blocked `P6-01`, `P6-02`, `P6-03`, `P6-04`, `P6-05a`, and `P6-07` exploit assertions!
  5. Confirm empty frozen diffs across `SlabCore.lean`, all Phase 1–5 modules, `data/`, and `audits/`. Update `STATE.md` (< `60` lines) & `DECISIONS.md`, commit cleanly on local `main` (**do not push**), and report for Gemini closeout audit.
