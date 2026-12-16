# State

- **Release Status**: **`v0.9.0` HOLD** pending Gemini verification of the whole-package Gate 3 remediation, ChatGPT closure audit, and Bryan's authorization (local `main`, unpushed, untagged).
- **Production / Audit Chain**: `d420601` -> ChatGPT whole-repo audit `442d8b3` -> Gemini adjudication `b2f010d` -> Claude Code remediation (Groups A-E, this branch).
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Anaconda Python `3.9.7` / `SciPy 1.7.1`.
- **Bryan decisions applied**: (1) `WR-09`: "Contains" and "may contain" are disjoint, and "Contains" lists only effective direct allergens (set-equal on every compliant run). (2) `WR-07`/`WR-G02`: Option A (custom CSVs emit `canonical*` constants for `Frozen*` evaluators plus `Custom*` evaluators on the caller's rows).

## Remediation (on `b2f010d`)

- **Group A**: `WR-01` `checkCombinedAcyclic` (Kahn ranks over same-line order + rework edges) wired into `checkScheduleInputsValid`, with `checkCombinedAcyclic_sound : CombinedCausalOrder runs` and no-cycle corollaries; Python mirror. `WR-02` exact LP shapes and strict exact rationals.
- **Group B**: `WR-05`+`G01` single-pass templates and honest CSV provenance; `WR-06` doc-comment sanitizer; `WR-07`+`G02` Option A in Phases 6-9; `WR-04` atomic multi-output CLI (validate, render all, then write).
- **Group C**: `WR-03`+`G03` shared `_seq` across Phase 5-7 entry points; `WR-13` 8 module constants frozen.
- **Group D**: `WR-08` greedy planner labels unresolved possible exposure; `WR-09` per Decision 1; `WR-12` B7 wording; SPEC §13 note.
- **Group E**: `WR-10` AxiomAudit complete + Lean environment audit (`scripts/axiom_audit.lean`); `WR-11` lexer-aware banned-construct scan and 9-file attack manifest (`scripts/ci_audit.py`, `scripts/attack_manifest.json`); CI uses all three.

## Verified (this branch)

- `lake build` 68 jobs, 0 warnings; `AllergenGraph.lean` 0 imports.
- Lean environment: 3,792 compiled theorems under `RobustFormulation.*`, 0 custom axioms, 0 nonstandard dependencies; 1,349 explicit public theorems = 1,349 unique `AxiomAudit.lean` targets (0 missing, 0 stale, 0 duplicates).
- Python: `test_solve_and_emit` 197/197, `test_allergen_verify` 79/79, `test_ci_audit` 15/15 (0 skips).
- Attacks: 9/9 match the manifest; `WholeRepoAttack.lean` now fails at lines 13 (`WR-01`) and 54 (`WR-09`) only.
- Witnesses: 7/7 Phase 1-8.1 byte-identical; `Phase9Witnesses.lean` changed only by the `WR-12` docstring (SHA-256 `b0353c85…` -> `7be800c5…`).
- Frozen files (Phase 1-8.1 modules, `data/`, `audits/`, README, AGENTS, CLAUDE, REPRODUCIBILITY, CITATION, `.zenodo.json`): no diff from `b2f010d`.

## Next Actions

1. Gemini: verify the remediation (`audits/v0.9-whole-repo/` handoff closeout in Claude's message to Bryan).
2. ChatGPT: closure audit.
3. Bryan: authorize the `v0.9.0` release (push, tag, Zenodo).
