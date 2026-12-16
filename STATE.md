# State

- **Phase**: **Phase 9 (`Option 9B — AllergenGraph`) Gate 3 adjudicated by Gemini; Claude Code remediation pending on local `main` (unpushed)**
- **Baseline / Remote**: `origin` = `https://github.com/bryanquocle/robust-formulation-lean` (public, Apache-2.0); `v0.8.1` (`ac1ff24`, Zenodo `10.5281/zenodo.25260307` / `25260308`); Phase 9 freeze `40a4b7b`; impl `6ec640a`; ChatGPT audit `26ab178`
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Python `C:\Users\bryan\anaconda3\python.exe` (Python `3.9.7`, SciPy `1.7.1`; `allergen_verify.py` stdlib-only)
- **Phase 9 Gate 3 Adjudication**:
  - `audits/phase-9/Phase9-Gemini-Adjudication.md` & `audits/phase-9/Phase9-Claude-Remediation.md`.
  - **15 total findings**: `P9-01`–`P9-12` reproduced plus 3 independent Gemini findings (`P9-G01` forged-run/validity bypass in `checkRunStrictDedicatedFree`, `P9-G02` duplicate `reworkParents` $2^n$ blowup, `P9-G03` non-antichain `K` ignored).
  - **10 release-blocking**: `P9-01`, `P9-02`, `P9-03`, `P9-04`, `P9-05`, `P9-07`, `P9-08`, `P9-10`, `P9-12`, `P9-G01`; **5 non-blocking**: `P9-06`, `P9-09`, `P9-11`, `P9-G02`, `P9-G03`.
- **Verified Baseline (`26ab178`)**: `lake build` 68 jobs, 0 warnings; AxiomAudit `1182` theorems, standard axioms only; `Phase9Attack.lean` exit 0; Python `36/36` + `172/172`, 0 skips; `8/8` witnesses byte-identical (`96905cbd`); `AllergenGraph.lean` 0 imports; `Phase9-Handoff.md` replay exit 0.
- **Open Policy Sign-offs for Bryan**: narrow `SPEC.md §13.3 B2`/`B7` reconciliation (`P9-07`), Tier 2/3 `Line_B` allergen-free policy (`P9-05`), and `possibleCrossContactResidue` equipment carryover policy (`P9-06`).
- **Release & CI Guardrails**: Keep CI `--` comment-skipping grep; update CI `AxiomAudit` count when adding `Phase9Gate3` theorems. Bump `.zenodo.json`/`CITATION.cff` only when cutting `v0.9.0`.
- **Next 3 Actions**:
  1. Bryan: confirm `SPEC §13.3` reconciliation (`B2`/`B7`), `Line_B` policy, and `P9-06` carry-over rule.
  2. Claude Code: execute Waves 1–6 per `audits/phase-9/Phase9-Claude-Remediation.md`.
  3. Gemini: Phase 9 Gate 3 closeout audit before any `v0.9.0` push/Zenodo deposit.
- **Active Blockers**: 10 blocking Gate 3 findings awaiting Claude Code remediation.
