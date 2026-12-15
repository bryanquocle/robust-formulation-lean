# State

- **Phase**: **`v0.8.1` public on GitHub & Zenodo (2026-12-15); Phases 1–8.1 closed; ready to scope Phase 9**
- **Baseline / Remote**: `origin` = `https://github.com/bryanquocle/robust-formulation-lean` (public, Apache-2.0); `main` at `52104de` (post-tag commits `6077ffc`, `a676437`, `52104de`; annotated tag `v0.8.1` at `ac1ff24`).
- **Zenodo**: Concept DOI `10.5281/zenodo.25260307`; `v0.8.1` Version DOI `10.5281/zenodo.25260308` (`https://zenodo.org/records/25260308`); deposited via API (future releases are NOT auto-archived and require scripted new-version upload on the concept record).
- **CI & Verification**:
  - GitHub Actions (`Verify Lean 4 Proofs & Python Certificates`) green on `main` (run `49676762028`): `lake build` `62` jobs, `AxiomAudit` `1,059` theorems (standard axioms only), attacks `0/1(7)/0/0/0`, Python `3.11` `172/172` OK with `7/7` byte-identical witnesses; all `58` benchmarks preserved.
  - Note: CI on tag `v0.8.1` (`ac1ff24`) fails only on the pre-`6077ffc` comment grep; tag kept intact.
- **Future-Release Rules**:
  1. Treat `v0.8.1` (`ac1ff24`) + `52104de` as baseline for the next phase.
  2. Bump version in `.zenodo.json` and `CITATION.cff` on any release, and include `doi: 10.5281/zenodo.25260307` in `CITATION.cff`.
  3. Keep the CI comment-skipping banned-construct grep; never place banned tokens (`sorry`, `admit`, `native_decide`, `ofReduceBool`) in non-comment text.
- **Next 3 Actions**:
  1. Scope Phase 9 (`EvidenceCore` / `AllergenGraph` / `TimeSeriesCore`).
  2. Freeze Phase 9 spec & handoff on baseline `52104de`.
  3. Implement & audit Phase 9.
- **Active Blockers**: None.
