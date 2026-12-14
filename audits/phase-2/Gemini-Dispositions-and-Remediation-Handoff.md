# Gemini Phase 2 Audit Dispositions & Remediation Handoff for Claude

- **Baseline Audited:** `435939c` (`lake build` 14 jobs clean; `lake env lean audits/phase-2/Phase2Attack.lean` exit 0 — every counterexample independently reproduced).
- **Recovery Commit:** `3179371` (`BoxRobust.lean` preserved outside repo at `C:\Users\bryan\dev\rt00-backup\BoxRobust.lean.2026-12-14.bak`, recovered from `435939c`, `scripts/pack_context.ps1` hardened).
- **Important:** Keep `audits/phase-2/Phase2-Handoff.md` and `audits/phase-2/Phase2Attack.lean` **unchanged** as baseline evidence. Put new regression tests in a new module `RobustFormulation/Phase2Regressions.lean` (plus Python unit checks).

---

## 1. Per-ID Disposition Matrix

| ID | Classification | Affected `SPEC.md` Clause | Required Change | Expected Verdict / Test |
| --- | --- | --- | --- | --- |
| `RT-00` | Tooling defect (FIXED) | Workspace hygiene | Already fixed & committed in `3179371` (`pack_context.ps1` positional binding & `.lean`/tracked-file guard). | Multi-file invocation writes `context_bundle.md` only; `-OutFile *.lean` throws. |
| `RT-01` | Impl. defect | §1 Role–Group Consistency (`9 CFR 318.22(a)(2)–(3)`) | Add `roleGroupValid` to `checkLineValid`: `.skeletalMeat`/`.poultryMeat` $\to$ `.group1`; `.binderSPI` $\to$ `.group2`; `.waterIce`/`.salt` $\to$ `.none` (with `protein = [0,0]`); `.seasoning` $\to$ `.group2 ∨ (.none ∧ protein = [0,0])`. | `swap {spi with proteinGroup := .group1}` and `swap2 {spi with proteinGroup := .group1}` $\to$ `evaluate = .invalid` (`checkRobust = false`). Positive control: valid `swap2` fails branch 2 (`indeterminate`); valid meat blend $\to$ `verified`. |
| `RT-02` | Impl. defect + TCB | §1 Duplicate IDs & §5 TCB | Enforce in `checkValid` that any two lines with equal `ing.name` have identical `role`, `proteinGroup`, COA intervals, and `costPerKg`. Document in TCB that canonical `name`/`role`/`proteinGroup` come from a trusted ingredient master. | `dup {spi with role := .waterIce}` and `dup2 {spi with role := .seasoning}` $\to$ `evaluate = .invalid`. Positive control: two split `beef_80_20` rows with identical metadata aggregate cleanly and return `verified`. |
| `RT-03` | Spec defect + TCB | §1–§2 Poultry Cap (`9 CFR 319.180(a)`) & §5 TCB | Add `.poultryMeat` to `IngredientRole`, `maxPoultryExclWater := 3 / 20` to `FSISLimits` (`defaultFSISLimits`), poultry cap `roleSum .poultryMeat b ≤ lim.maxPoultryExclWater * (1 - roleSum .waterIce b)` in `Compliant`, `RobustEndpoints`, `boxRobust`, and `checkRobust`. | `bird` (with `chicken.role := .poultryMeat`, 20% poultry vs. 13.23% cap) $\to$ `evaluate = .indeterminate` (`checkRobust = false`). Positive control: 10% poultry + 65% beef + 11.8% water + 11.7% lean pork/trim $\to$ `verified`. |
| `RT-04` | Spec defect | §1–§2, §4 Shrink Coverage (`W_fin ≥ 0`) | Add `1 - Y ≤ W` to `Compliant`, `shrinkCoverage : AffineLower (lowerSum moistureK b) 1 (-1) lim.cookYield` to `RobustEndpoints` & `checkRobust`, proved in `boxRobust`. Failed/partial shrink coverage on valid inputs returns `.indeterminate`. | `dry` (`W_raw = 0.0493 < 0.08`) $\to$ `evaluate = .indeterminate`. Test exact boundary `W_raw = 1 - Y_lo` (passes), just below `1 - Y_lo` (`.indeterminate`), and interval `[0.10, 0.14]` spanning `1 - Y_lo = 0.12` (`.indeterminate`). |
| `RT-05` | Impl. / API defect | §2–§3, §4 Frozen Benchmark vs. Generic API | Add `checkLimitsValid` to `checkValid` (all limits in `[0,1]`, `minSalt ≤ maxSalt`, rejects `minProtein = -1` as `.invalid`). Add `checkFrozenFSISBenchmark` / `evaluateFrozenFSISBenchmark` fixed to `defaultFSISLimits`. | `evaluate {L with minProtein := -1} flat = .invalid`; `evaluateFrozenFSISBenchmark fatty = .indeterminate`; `evaluateFrozenFSISBenchmark (validBlend) = .verified`. |
| `G-01` | Impl. hardening | §1 COA & Cost Domain | Enforce `0 ≤ lo ∧ lo ≤ hi ≤ 1` on `fat/moisture/protein/salt` and `0 ≤ costPerKg` in `checkLineValid`. | Negative fat or cost $> 0$ failure $\to$ `evaluate = .invalid`. Positive control: `[0, 1]` valid COA $\to$ passes `checkValid`. |
| `G-02` | Proof hardening | §3 Yield Guard | Pull `lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1` into `RobustEndpoints` alongside `0 < lim.cookYield.lo`. | `boxRobust` itself cannot be instantiated with `Y_lo > Y_hi` or `Y_hi > 1`. |
| `RT-06` | Integration risk | §3 Weak Duality (`ε = 0`) | Reject `cert.epsilon < 0` in `checkPrimalDual`; keep `epsOptimal` general for `ε ≥ 0`; require `epsilon = 0` exact certificates in Phase 3 Price-of-Robustness reporting. | Gap 1 passes at `epsilon = 1`, rejected at `epsilon = 0`, negative `epsilon` rejected; Phase 3 uses `epsilon = 0`. |
| `RT-07` / `G-03` | Integration risk | §3–§4 LP Binding & `farkasIneq` | Add exact vector-length checks (`primal.length == n`, `dual.length == m`, `ray.length == m`) to `checkPrimalDual` / `checkFarkas`, prove inequality-form `farkasIneq` / `checkFarkasIneq`, and in Phase 3 bind certificates via canonical `buildRobustLP` + bridge theorem to `RobustEndpoints`. | Length-mismatched certificates return `false`; Phase 3 tests a same-size LP matrix with one altered coefficient (must fail bridge/check) and ensures failed recipe never implies global infeasibility without `checkFarkasIneq` on `buildRobustLP`. |
| `RT-08` | Python impl. defect | Phase 3 CSV Ingestion | Parse COA intervals and `cost_per_kg` in `python/solve_and_emit.py` using `decimal.Decimal`; reject `not is_finite()` (`NaN`/`Inf`), `Decimal` ordering failures, negative costs, and duplicate ingredient names. | `0.20000000000000001 / 0.20 / 0.20` rejected; `NaN` cost rejected; valid `data/sausage_ingredients.csv` passes. |

---

## 2. Clean Split: Remediation vs. Phase 3

### Remediation Commit(s) (Do Now — Before Phase 3)
1. **Lean Kernel Hardening (`Types.lean`, `BoxRobust.lean`, `Checker.lean`, `AxiomAudit.lean`):**
   - Implement `RT-01`–`RT-05`, `G-01`, `G-02`, `RT-06` (`0 ≤ cert.epsilon`), and `RT-07`/`G-03` (length checks + `farkasIneq` / `checkFarkasIneq`).
   - Add `RobustFormulation/Phase2Regressions.lean` (imported or built cleanly via `lake env lean` / `lakefile.toml`) testing **every rejection AND positive control** from the matrix above, plus both sides (`< 1%`, `= 1%`, `> 1%`) of the `9 CFR 318.22(b)` Group 2 protein threshold and shrink-coverage boundary (`=`, `<`, spanning).
2. **Python CSV Fix (`python/solve_and_emit.py`):**
   - Implement `RT-08` (`Decimal`, `is_finite()`, duplicate ingredient check) and verify both valid CSV and adversarial `0.20000000000000001` / `NaN` test inputs.
3. **Closeout & Handback:**
   - Run `lake build`, verify `#print axioms` in `AxiomAudit.lean` (zero `sorryAx`, no `native_decide`), run `Phase2Regressions.lean` and CSV checks, update `STATE.md` (`< 60` lines), commit cleanly, and send commit IDs to Gemini for closeout audit.

### Phase 3 Integration (After Gemini Closes Out Remediation)
- Implement `buildRobustLP` + bridge theorem to `RobustEndpoints`, wire `checkFarkasIneq` into `evaluate` for the `.infeasible` verdict, install `scipy`/`numpy` (with Bryan's OK), and emit `Witnesses.lean` (Cases A–D, `epsilon = 0` Price of Robustness, altered-matrix mismatch test).
