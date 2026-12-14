# Project State

- **Current Phase:** Phase 1 Complete (Spec Hardened after ChatGPT Audit) -> Ready for Phase 2 (Claude)
- **Last Updated:** 2026-12-14

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build`:** Passing (`Build completed successfully (14 jobs).`, zero `sorry`s)
- **`#print axioms`:** `'RobustFormulation.checkIntervalValid_sound' does not depend on any axioms`
- **CSV Check:** `python python/solve_and_emit.py --validate-csv` passed (6 rows, roles & protein groups valid)
- **Environment:**
  - `git` installed (`2.36.1`)
  - `lean` / `lake` `v4.36.0` installed locally
  - `python` 3.10.4 installed (`scipy` / `numpy` not yet installed; run `pip install -r python/requirements.txt` before Phase 3)

## Next 3 Actions (Phase 2 — Claude)
1. Implement and prove `BoxRobust` universal endpoint theorems across COA box $A$ and cook yield $Y \in [\underline{Y}, \overline{Y}]$, covering both `9 CFR 318.22(b)` added-water branches, in `RobustFormulation/BoxRobust.lean`.
2. Implement and prove `WeakDuality` and `Farkas` soundness theorems in `RobustFormulation/Certificates.lean`.
3. Implement computable `checkRobust` and `checkRobust_sound` in `RobustFormulation/Checker.lean`, audit with `RobustFormulation/AxiomAudit.lean`, and include Case D (meatless soy-water rejection) in Phase 3.

## Citation Audit (2026-12-14, Claude)
- SPEC citations checked against eCFR: 30% fat, 40% fat + added water (319.180(a)), 318.22(b) formula, 424.21(c) 2% SPI are regulatory; 65% meat floor, protein, salt, seasoning are house specs. Values unchanged. See DECISIONS.md.

## Active Blockers
- None.
