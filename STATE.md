# State

- **Phase**: **`v0.8.1` public (GitHub/Zenodo); Phase 9 (`Option 9B — AllergenGraph`) SPEC §13 frozen; awaiting Claude implementation**
- **Baseline / Remote**: `origin` = `https://github.com/bryanquocle/robust-formulation-lean` (public, Apache-2.0); `v0.8.1` (`ac1ff24`, Zenodo `10.5281/zenodo.25260307` / `25260308`) + `26cb180`
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Python `C:\Users\bryan\anaconda3\python.exe` (Python `3.9.7`, SciPy `1.7.1`; `allergen_verify.py` stdlib-only)
- **Frozen Phase 9 Spec & Dataset**:
  - `SPEC.md §13`, `data/allergen_skus.csv` (`7` SKUs), `audits/phase-9/Phase9-Spec-and-Handoff.md`.
  - Pure discrete module `AllergenGraph.lean` (zero imports from `RobustFormulation`), 2-level FDA Edition 5 taxonomy (12 tree nuts, coconut excluded), DAG rework closure, `21 CFR 117.135` separation, Dilworth antichain wash lower bound, `7` benchmarks (`B1–B7`).
- **Release & CI Guardrails**: Keep CI `--` comment-skipping banned-construct grep; bump `.zenodo.json` / `CITATION.cff` (with DOI `10.5281/zenodo.25260307`) only at next release tag (`v0.9.0`).
- **Next 3 Actions**:
  1. Claude: Implement Phase 9 per `audits/phase-9/Phase9-Spec-and-Handoff.md`.
  2. Gemini: Independent Phase 9 Gate 2 closeout audit.
  3. ChatGPT / Gemini: Phase 9 Gate 3 adversarial audit & remediation.
- **Active Blockers**: None.
