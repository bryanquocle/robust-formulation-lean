# State

- **Phase**: **Phase 9 (`Option 9B — AllergenGraph`) implemented on local `main` (unpushed); awaiting Gemini Gate 2 closeout audit**
- **Baseline / Remote**: `origin` = `https://github.com/bryanquocle/robust-formulation-lean` (public, Apache-2.0); `v0.8.1` (`ac1ff24`, Zenodo `10.5281/zenodo.25260307` / `25260308`); Phase 9 spec freeze `40a4b7b`
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Python `C:\Users\bryan\anaconda3\python.exe` (Python `3.9.7`, SciPy `1.7.1` for Phases 1–8.1; `allergen_verify.py` stdlib-only)
- **Phase 9 deliverables**:
  - `RobustFormulation/AllergenGraph.lean` (zero imports): 9-category / 12-tree-nut taxonomy (coconut excluded), fail-closed profiles, rework DAG (`acyclic_irrefl`, `rework_transitive_sound`), 117.135 line simulation, `antichain_wash_lower_bound`, `no_wash_between_implies_subset`, verdicts, 9-bit separation, Tier 1/2 wrappers.
  - `RobustFormulation/Phase9Witnesses.lean` (generated, `--emit-phase9`, SHA-256 prefix `96905cbd`): Tier 3 frozen wrappers + B1–B7.
  - `RobustFormulation/Phase9Regressions.lean`: adversarial cases + kernel brute force over all `720` zero-wash orders.
  - `python/allergen_verify.py` (stdlib only) + `python/test_allergen_verify.py` (`36` tests).
- **Verification (Phase 9 commit)**: `lake build` 68 jobs, 0 warnings; AxiomAudit `1182` theorems (1059 + 123), standard axioms only; attacks Phase5 `0`, Phase6 `1` (7 errors), Phase7/8/8.1 `0`; Python `172/172` + `36/36`, 0 skips; 8/8 witnesses byte-identical (Phase 1–8.1 hashes unchanged); `git diff 40a4b7b` empty on frozen files.
- **Spec deviations (logged in `DECISIONS.md`)**: B7 Line_A control uses a milk wash (walnut `< LOD` history conflicts with SKU0's tree-nut-free claim under rule (iii), so the walnut variant is proved `.indeterminate`); `deriving BEq` dropped (blocks core list membership decidability); `Antichain` stated as `List.Pairwise Incomparable`.
- **Release & CI Guardrails**: CI keeps the `--` comment-skipping grep, expects `1182` audited theorems, runs both Python suites. Bump `.zenodo.json` / `CITATION.cff` (DOI `10.5281/zenodo.25260307`) only when cutting `v0.9.0`.
- **Next 3 Actions**:
  1. Gemini: Phase 9 Gate 2 closeout audit.
  2. ChatGPT / Gemini: Phase 9 Gate 3 adversarial audit & remediation.
  3. Bryan: decide on `v0.9.0` release (push + Zenodo new version) after Gate 3.
- **Active Blockers**: None.
