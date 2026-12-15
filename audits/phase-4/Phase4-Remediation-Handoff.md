# Phase 4 Gate 3 — Remediation Handoff for Claude Code

**Date:** 2026-12-14  
**Auditor Role:** Independent mathematical architect, formal-methods auditor, and food-science reviewer (Gemini)  
**Baseline Implementation:** `01a5ee8`  
**Adversarial Audit Baseline:** `f97ce08` (`audits/phase-4/Phase4-Handoff.md`, `audits/phase-4/Phase4Attack.lean`)  
**Status:** Dispositions finalized; **Claude Code is cleared to execute Phase 4 remediation**.

---

## 1. Approved Remediation Scope

Phase 4 remediation resolves **two blocking defects** (`P4-01`, `P4-03`) and incorporates **three non-blocking regression/documentation improvements** (`P4-02`, `P4-06`, `P4-07`), while formally **deferring two physical/modeling extensions** (`P4-04`, `P4-05`) to a separately specified Phase 5.

### Mandatory Correctness Fixes (Block Phase 4 Closure)
1. **P4-01** — Enforce `xs.length == ings.length` inside `evaluateCoupledWithFarkas` (`RobustFormulation/CoupledSimplex.lean:479–486`) before calling `blendOf ings (Vec.ofList xs)`, returning `.invalid` on mismatch even when a valid Farkas ray is supplied. Prove `evaluateCoupledWithFarkas_length_mismatch`.
2. **P4-03** — Add frozen Phase 4 benchmark wrappers (`checkFrozenCoupledBenchmark`, `evaluateFrozenCoupledBenchmark` + soundness theorems) in `CoupledSimplex.lean` aligned with v1 `RT-05`, and emit a designated Price of Robustness verifier (`checkDesignatedCoupledPoR` + `coupledA_designated_por_certified`) in `RobustFormulation/Phase4Witnesses.lean` binding `L` (`defaultFSISLimits`), `Witnesses.ings`, `Witnesses.noms`, `Witnesses.yNom` (`9/10`), and `ε = 0`.

### Optional / Assurance & Documentation Improvements (Non-Blocking, Included in Scope)
3. **P4-02** — Add negative rounding regressions in `Phase4Regressions.lean` verifying that rounded/discretized percentages fail `evaluateFrozenCoupledBenchmark` unless re-verified; document mandatory re-verification of rounded export values in `solve_and_emit.py`.
4. **P4-06** — Add an explicit scope docstring on `LinCoeff.coupledUpper` (`CoupledSimplex.lean:89–90`) stating universal soundness (`≤` bound) and exact attainment on `k_i ∈ {-4, 0, 1}`, plus keep the `salty` (`⟨0, 0, 0, 2⟩`) conservatism example as a permanent regression.
5. **P4-07** — Promote the independent 3-row Case C Farkas ray (`proteinRay` on rows 1, 6, 15 with weights `2/25, 4/5, 1` and margin `204/12500 = 51/3125`) into `Phase4Regressions.lean`.

### Explicitly Deferred Items (Phase 5)
- **P4-04** — Non-zero operational safety margins, weighing/process-loss tolerances.
- **P4-05** — Residual ash, carbohydrate, and non-measured macro-component bounds on meat ingredients.

---

## 2. Preserved Benchmark Constants (Exact Rational Values, USD/kg Raw Batch)

Unless an independently demonstrated mathematical error receives explicit user approval, **all five exact benchmark results must remain byte-for-byte / value-identical**:

| Benchmark Quantity | Exact Rational (USD/kg raw) | Approximate USD/kg |
| :--- | :--- | :--- |
| Nominal optimum | `25014841/8125000` | `$3.078750` |
| Independent-box optimum (v1) | `75400032293/20200000000` | `$3.732675` |
| Coupled optimum (Phase 4) | `2319860921/650000000` | `$3.569017` |
| Coupled Price of Robustness (`ε = 0`) | `24513357/50000000` | `$0.490267` |
| Box over-conservatism removed | `1719064309/10504000000` | `$0.163658` |

---

## 3. Finding-by-Finding Adjudication Table

| ID | Disposition | Severity | Primary Location | Reproduction & Reasoning | Impact Area | Blocks Closure |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **P4-01** | **ACCEPT — implementation defect requiring remediation** | **High** | `CoupledSimplex.lean:479–486`; `Phase4Attack.lean:7,8,13` | Verified in `Phase4Attack.lean`: `evaluateCoupledWithFarkas` calls `blendOf ings (Vec.ofList xs)` directly, silently dropping `extra` elements or zero-padding short lists (`extra` returns `.infeasible` with a valid Case C ray instead of `.invalid`). Note: `evaluateCoupled` takes a sized `Blend` (`Vec Rat 6`), so the bug sits specifically at the `List Rat` entry point `evaluateCoupledWithFarkas`. | Input validity; certificate soundness at `List Rat` API boundary | **Yes** |
| **P4-02** | **ACCEPT — regression or assurance improvement** | **Medium** | `CoupledSimplex.lean` / `Phase4Witnesses.lean` (`coupledBlend`); `Phase4Attack.lean` (`rounded`) | Verified exact `Fraction` check: displayed 4-dp/3-dp figures `[0.402, 0.330, 0.220, 0.0176, 0.0155, 0.0150]` sum to `10001/10000` (`100.01%`); truncating water to `0.2199` yields raw fat `132027/500000` and finished fat `@0.88` = `30.006136% > 30%` (`.indeterminate`), while normalizing by `10001/10000` gives seasoning `0.0149985 < 0.015` and raw fat `0.2640276 > 0.264`. Lean's exact `Rat` solver works as intended; risk is misuse of unverified rounded display values. | Numerical robustness; commercial usability | No |
| **P4-03** | **ACCEPT — implementation defect requiring remediation** | **Medium–High** | `CoupledSimplex.lean:297–300, 548–554`; `Phase4Witnesses.lean:31–33`; `Phase4Attack.lean` (`lowCert`, `highCert`, `changedNom`) | Verified exact nominal sensitivity: `@0.88` nominal is `$3.012337` (PoR `$0.556680`), `@0.90` is `$3.078750` (PoR `$0.490267`), `@0.92` is `$3.145163` (PoR `$0.423854`). Generic `checkCoupledPriceOfRobustness` intentionally accepts parameterized `yNom`/`noms`, which is useful for general callers, **but** unlike v1 (`RT-05`) Phase 4 lacks a frozen benchmark wrapper and a designated Case A PoR predicate binding `L`, `Witnesses.ings`, `Witnesses.noms`, `Witnesses.yNom = 9/10`, and `ε = 0`. | Benchmark identity; API contract consistency with v1 `RT-05` | **Yes** |
| **P4-04** | **DEFER — legitimate future research or model extension** | Low (scope) | `Phase4Attack.lean` (`lot`); `SPEC.md` | Verified `(0.1104 - 0.0001)/0.92 = 11.98913%`. Optimal LP solutions naturally lie on active constraint vertices (`0.264 @ 0.88`, `0.4848 @ 0.92`, `0.1104 @ 0.92`). Guard-banding belongs in explicit operational margin parameters (Phase 5), not implicit tightening of statutory numbers in Phase 4. | Physical realism; commercial usability | No |
| **P4-05** | **DEFER — legitimate future research or model extension** | Low–Medium (scope) | `CoupledSimplex.lean` (`CoupledEndpoints`); `Phase4Attack.lean` (`residualLot`) | Verified `beef + pork = 0.731904`; a 1% unmodeled residual subtracts `0.79555 pp` from moisture-proxy calculation (`39.20445%` vs `40%`). Under `SPEC.md §7`, meat closure explicitly models measured components `f + w + p + s ≤ 1` without guessing unmeasured ash/carbohydrate residuals without supplier COA evidence. Defer to Phase 5 COA-backed closure extensions. | Physical realism; commercial usability | No |
| **P4-06** | **ACCEPT — documentation or specification clarification** | Low | `CoupledSimplex.lean:89–90`; `Phase4Attack.lean` (`salty`) | Verified `salty` (`moisture = [0.1, 0.1]`, `salt = [0, 1]`) with `k = ⟨0, 0, 0, 2⟩`: exact supremum is `1.8` whereas `coupledUpper` gives `min(2, 1.9) = 1.9`. Soundness (`actual ≤ coupledUpper`) still holds globally. Because every row in all 22 LP constraints uses only `k_i ∈ {-4, 0, 1}`, tightness loss does not affect any LP constraint or benchmark. | Mathematical API clarity | No |
| **P4-07** | **ACCEPT — regression or assurance improvement** | Info (High assurance) | `Phase4Attack.lean` (`proteinRay`); `Phase4Witnesses.lean` | Verified exact arithmetic on rows 1, 6, 15 with multipliers `2/25, 4/5, 1`: yields strictly positive Farkas slack `204/12500 = 51/3125 = 0.01632 > 0`. Provides a minimal human-auditable certificate of Case C infeasibility under the coupled simplex. | Proof assurance; human auditability | No |

### Independently Discovered Residual Finding (Do Not Fix in Frozen v1)
- **Frozen v1 `evaluateWithFarkas` (`RobustFormulation/RobustLP.lean:336–343`):** Exhibits the identical `List Rat` length-mismatch behavior (`blendOf ings (Vec.ofList xs)` drops extra weights and zero-pads short lists). Because v1 Lean modules are **frozen** (`AGENTS.md` / governance contract), **DO NOT modify `RobustLP.lean`**. This defect is logged in `DECISIONS.md` as a known frozen-v1 limitation (`Phase 4` fixes `evaluateCoupledWithFarkas` only).

---

## 4. Architectural Question Rulings (A–I)

- **A (Length mismatch in `evaluateCoupledWithFarkas`):** **Yes.** Reject mismatched `xs.length != ings.length` with `.invalid` before constructing `blendOf ings (Vec.ofList xs)`, even when a valid Farkas ray is provided.
- **B (Frozen benchmark wrappers analogous to v1 `RT-05`):** **Yes.** Add `checkFrozenCoupledBenchmark` and `evaluateFrozenCoupledBenchmark` (fixed to `defaultFSISLimits`) and their soundness theorems in `CoupledSimplex.lean`.
- **C (Designated PoR binding):** **Yes.** Keep `checkCoupledPriceOfRobustness` generic for scenario exploration, and emit `checkDesignatedCoupledPoR` + `coupledA_designated_por_certified` in `Phase4Witnesses.lean` binding `defaultFSISLimits`, `Witnesses.ings`, `Witnesses.noms`, `Witnesses.yNom` (`9/10`), and `ε = 0`.
- **D (Rounded/discretized formulations):** **Yes.** Any rounded or discretized formulation must undergo independent re-verification through `evaluateCoupled` / `evaluateFrozenCoupledBenchmark` before claiming `.verified` status or production suitability.
- **E (Classification of `P4-06`):** **Limitation of the generic mathematical API**, not an implementation defect under `SPEC.md §7`. Soundness holds everywhere; exactness is only guaranteed for `k_i ∈ {-4, 0, 1}` (the entire coefficient family used by the 22 FSIS LP rows).
- **F (Formal proof of exact attainment for `k_i ∈ {-4, 0, 1}`):** **Defer.** Universal soundness + `salty` regression + scope docstring provide clean assurance without bloating Phase 4 remediation scope.
- **G (`P4-07` permanent regression):** **Yes.** Add `proteinRay` as a permanent Case C infeasibility theorem in `Phase4Regressions.lean`.
- **H (Physical extensions to Phase 5):** **Yes.** Defer ash/carbohydrate residuals, non-moisture process losses, weighing tolerances, and operational safety margins to a separately specified Phase 5 backed by COA uncertainty datasets.
- **I (Scope of compliance claims):** **No.** Neither v1 nor Phase 4 justifies standalone commercial plant release or full USDA/FSIS regulatory compliance outside the explicitly modeled arithmetic constraints (`SPEC.md §5` exclusions remain out of TCB).

---

## 5. Prioritized Implementation Sequence & Technical Obligations

### Step 1 — Lean Core Fixes (`RobustFormulation/CoupledSimplex.lean`)
1. **Fix `P4-01` (`evaluateCoupledWithFarkas`, lines 479–486):**
   ```lean
   def evaluateCoupledWithFarkas (lim : FSISLimits) (ings : List IngredientBox) (xs : List Rat)
       (ray : FarkasCert) : Verdict :=
     if xs.length != ings.length then .invalid
     else
       match evaluateCoupled lim (blendOf ings (Vec.ofList xs)) with
       | .indeterminate =>
           if checkFarkasIneq (buildCoupledRobustLP lim ings).m (buildCoupledRobustLP lim ings).n
               (buildCoupledRobustLP lim ings).A (buildCoupledRobustLP lim ings).b ray then .infeasible
           else .indeterminate
       | v => v
   ```
   - Update existing soundness theorem proofs (`evaluateCoupled_infeasible_sound` / `evaluateCoupledWithFarkas_verified_sound`) as needed for the `xs.length != ings.length` branch (`cases hlen : xs.length != ings.length`).
   - Add theorem:
     ```lean
     theorem evaluateCoupledWithFarkas_length_mismatch
         (lim : FSISLimits) (ings : List IngredientBox) (xs : List Rat) (ray : FarkasCert)
         (hlen : xs.length ≠ ings.length) :
         evaluateCoupledWithFarkas lim ings xs ray = .invalid
     ```
2. **Fix `P4-03` part 1 (Frozen Benchmark Wrappers):**
   ```lean
   def checkFrozenCoupledBenchmark (b : Blend) : Bool :=
     checkCoupledRobust defaultFSISLimits b

   def evaluateFrozenCoupledBenchmark (b : Blend) : Verdict :=
     evaluateCoupled defaultFSISLimits b

   theorem checkFrozenCoupledBenchmark_sound (b : Blend) :
       checkFrozenCoupledBenchmark b = true → CoupledCompliant defaultFSISLimits b

   theorem evaluateFrozenCoupledBenchmark_verified_sound (b : Blend) :
       evaluateFrozenCoupledBenchmark b = .verified → CoupledCompliant defaultFSISLimits b
   ```
3. **Clarify `P4-06` (`LinCoeff.coupledUpper`, lines 89–90):**
   - Add a docstring above `LinCoeff.coupledUpper` explaining that the `λ ∈ {0, 1}` dual-bound envelope is universally sound (`≥` max over `{z ≥ 0 : ∑ z ≤ 1}`) for all `k : Vec Rat 4`, and achieves the exact supremum whenever `k_i ∈ {-4, 0, 1}` (covering all 22 FSIS constraints), while remaining a conservative upper bound for other coefficient magnitudes (e.g., `2s`).

### Step 2 — Python Emitter & Tests (`python/solve_and_emit.py`, `python/test_solve_and_emit.py`)
1. Update `--emit-phase4` emission in `python/solve_and_emit.py` so `RobustFormulation/Phase4Witnesses.lean` additionally contains:
   - Exact designated PoR checker binding `Witnesses.ings`, `Witnesses.noms`, `Witnesses.yNom` (`9/10`), `defaultFSISLimits` (`L`), and zero tolerance:
     ```lean
     def checkDesignatedCoupledPoR (rob nom : PrimalDualCert) : Bool :=
       checkCoupledPriceOfRobustness L ings noms yNom rob nom

     theorem coupledA_designated_por_certified :
         checkDesignatedCoupledPoR coupledRobustCert nominalCert = true := by
       decide
     ```
   - Retain `coupledA_price_of_robustness_certified` and the 5 exact benchmark witnesses untouched.
   - Add a brief comment in the emitter / generated `Phase4Witnesses.lean` header reminding callers that rounded decimal tables are display-only and production candidates must pass `evaluateFrozenCoupledBenchmark` in exact `Rat`.
2. Regenerate `RobustFormulation/Phase4Witnesses.lean` (and verify `Witnesses.lean` remains byte-identical).
3. Add unit tests in `python/test_solve_and_emit.py`:
   - Confirm emitted `Phase4Witnesses.lean` defines `checkDesignatedCoupledPoR` and `coupledA_designated_por_certified`.
   - Confirm exact check catches a rounded decimal variant of `coupledBlend` failing feasibility.
   - Confirm deterministic regeneration byte-identity for both `Witnesses.lean` and `Phase4Witnesses.lean`.

### Step 3 — Regressions & Axiom Audit (`RobustFormulation/Phase4Regressions.lean`, `RobustFormulation/AxiomAudit.lean`)
Add permanent theorems in `RobustFormulation/Phase4Regressions.lean`:
1. **`P4-01` Length-Mismatch Guards:**
   - Extra weight (7 elements for 6-ingredient `ings`) + valid Case C Farkas ray `→ .invalid`.
   - Short weight (5 elements for 6-ingredient `ings`) + valid Case C Farkas ray `→ .invalid`.
2. **`P4-02` Rounding Rejection:**
   - Rounded blend (`water = 2199/10000`, `beef = 402/1000`, `pork = 33/100`, `salt = 176/10000`, `soy = 155/10000`, `seasoning = 15/1000`) fails `evaluateFrozenCoupledBenchmark` (`= .indeterminate`).
3. **`P4-03` Designated Benchmark & PoR Binding:**
   - `evaluateFrozenCoupledBenchmark coupledBlend = .verified` and rejects `unphysicalCornerLot` (`= .indeterminate`).
   - `checkDesignatedCoupledPoR` rejects altered nominal yield certificates (`yNom = 22/25` or `23/25` certificates from altered baselines) unless the exact designated `nominalCert` at `yNom = 9/10` is supplied, and rejects `ε = 1` under the designated predicate.
4. **`P4-06` Conservatism Bound:**
   - Constructive regression with `salty` (`moisture = [0.1, 0.1]`, `salt = [0, 1]`) and `k = ⟨0, 0, 0, 2⟩`: `LinCoeff.coupledUpper ⟨0, 0, 0, 2⟩ salty = 19/10`, whereas the maximizing corner `[f=0, w=1/10, p=0, s=9/10]` yields exact value `9/5`.
5. **`P4-07` Concise 3-Row Case C Ray:**
   - Permanent theorem verifying `checkFarkasIneq` and `evaluateCoupledWithFarkas ... = .infeasible` using the 3-row `proteinRay` (`rows 1, 6, 15` with weights `2/25, 4/5, 1`; `b^T y` slack `204/12500 = 51/3125 > 0`).

Update `RobustFormulation/AxiomAudit.lean` with `#print axioms` for every new theorem exported in `CoupledSimplex.lean`, `Phase4Witnesses.lean`, and `Phase4Regressions.lean`.

---

## 6. File Governance Rules

### Files Claude May Modify
- `RobustFormulation/CoupledSimplex.lean`
- `RobustFormulation/Phase4Witnesses.lean` (via `solve_and_emit.py --emit-phase4`)
- `RobustFormulation/Phase4Regressions.lean`
- `RobustFormulation/AxiomAudit.lean`
- `python/solve_and_emit.py`
- `python/test_solve_and_emit.py`
- `STATE.md`, `DECISIONS.md` (closeout/remediation record only)

### Files Claude Must Preserve Untouched
- All frozen v1 Lean modules (`Types.lean`, `BoxRobust.lean`, `Certificates.lean`, `Checker.lean`, `RobustLP.lean`, `Witnesses.lean`, `Phase2Regressions.lean`, `Phase3Regressions.lean`)
- `SPEC.md` (already covers §7 contracts)
- `data/*.csv`
- `audits/phase-2/`, `audits/phase-3/`
- `audits/phase-4/Phase4-Spec-and-Handoff.md`
- `audits/phase-4/Phase4-Handoff.md`
- `audits/phase-4/Phase4Attack.lean` (**preserve unchanged** as historical attack evidence)
- `audits/phase-4/Phase4-Remediation-Handoff.md` (this handoff)

---

## 7. Required Verification Commands & Replay Expectations

Run using the established repository environment (`C:\Users\bryan\anaconda3\python.exe`, Lean `v4.36.0`):

1. `lake build`
   - Must succeed with exit 0, zero errors, zero `sorry`, zero warnings, zero `native_decide`, zero `ofReduceBool`.
2. `lake env lean RobustFormulation/AxiomAudit.lean`
   - Confirm every theorem depends only on subsets of `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`.
3. `lake env lean audits/phase-4/Phase4Attack.lean`
   - **Expected negative replay on `P4-01`:** Lines 7, 8, and 13 MUST NOW FAIL because `evaluateCoupledWithFarkas` returns `.invalid` instead of `.infeasible`/`.verified` on mismatched weight lengths (`extra` / `reordered` vs short/long). All `P4-02`–`P4-07` demonstrations remain as expected behavior notes. Document the exact failing line numbers from `Phase4Attack.lean` in `DECISIONS.md`.
4. `C:\Users\bryan\anaconda3\python.exe -m unittest python/test_solve_and_emit.py`
   - All tests pass (0 failures).
5. **Byte-identity check:**
   - Re-run `python/solve_and_emit.py` and `--emit-phase4` and confirm `git diff` on `Witnesses.lean` is completely empty and regenerated `Phase4Witnesses.lean` is byte-identical.
6. **Frozen file integrity check:**
   - `git diff ad62966..HEAD -- RobustFormulation/Types.lean RobustFormulation/BoxRobust.lean RobustFormulation/Certificates.lean RobustFormulation/Checker.lean RobustFormulation/RobustLP.lean RobustFormulation/Witnesses.lean RobustFormulation/Phase2Regressions.lean RobustFormulation/Phase3Regressions.lean audits/phase-2 audits/phase-3` must be empty.

---

## 8. Final Definition of Done for Phase 4 Closure

Phase 4 is closed only when ALL of the following hold:
- [ ] `P4-01` length guard implemented and proven (`evaluateCoupledWithFarkas_length_mismatch`); `Phase4Attack.lean` stops on `P4-01` lines by design.
- [ ] `P4-03` frozen benchmark wrappers (`checkFrozenCoupledBenchmark`, `evaluateFrozenCoupledBenchmark`) and designated PoR theorem (`checkDesignatedCoupledPoR`, `coupledA_designated_por_certified`) implemented and tested.
- [ ] `P4-02`, `P4-06`, and `P4-07` permanent regressions and docstrings added in `Phase4Regressions.lean` and `CoupledSimplex.lean`.
- [ ] All 5 exact Phase 4 benchmark constants match Section 2 unchanged.
- [ ] `lake build` cleanly builds with 0 `sorry` / 0 warnings; `AxiomAudit.lean` confirms standard axioms only for all theorems.
- [ ] `python/test_solve_and_emit.py` passes completely and `Witnesses.lean` / `Phase4Witnesses.lean` regenerate byte-identically.
- [ ] Frozen v1 files, `audits/phase-2/`, `audits/phase-3/`, and `audits/phase-4/Phase4Attack.lean` are completely untouched.
- [ ] `DECISIONS.md` and `STATE.md` (< 60 lines) updated cleanly and committed on `main` (not pushed).
