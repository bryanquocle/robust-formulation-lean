# State

- **Release Status**: **`v0.9.0` HOLD** pending whole-package Gate 3 remediation, Gemini verification, ChatGPT closure, and Bryan authorization (local `main`, unpushed)
- **Production / Audit Chain**: Baseline `d420601` -> ChatGPT whole-repo audit `442d8b3` -> Gemini adjudication (pending commit)
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Anaconda Python `3.9.7` / `SciPy 1.7.1`
- **Verified Baseline (`442d8b3`)**: `lake build` 68 jobs (`0` warnings); `AxiomAudit` `1,246` theorems; Lean env ground-truth `2,149` `thmInfo` constants (`1,330` explicit public theorems, `84` missing from `AxiomAudit`, `0` nonstandard axioms anywhere); `WholeRepoAttack.lean` exit `0`; Python `172/172` + `62/62` (`0` skips); `8/8` canonical witnesses byte-identical; embedded replay exit `0`.
- **Accepted Release Blockers (`4` + `1` ext)**: `WR-01` (Phase 9 transitive rework+line cycle), `WR-02` (Python LP mirror float/ragged-matrix/untyped inputs), `WR-05` + `WR-G01` (Phases 1–6 template expansion & provenance), `WR-07` + `WR-G02` (custom-emitted `Frozen*` evaluator binding).
- **Pre-`v0.9.0` Required (`8` + `1` ext)**: `WR-03`+`WR-G03`, `WR-04`, `WR-06`, `WR-08`, `WR-10`, `WR-11`, `WR-12`, `WR-13`. Zero frozen Phase 1–8.1 Lean modules reopened.
- **Pending Bryan Decisions**: (1) `WR-09` disallow `declaredLabel` ∩ `palDeclared` overlap (rec: yes) + forbid extra unmodeled direct claims in `declaredLabel` (rec: exact `effectiveDirect`); (2) `WR-07`/`WR-G02` custom Tier 3 Option A (`canonical*` + `Custom*`, rec) vs Option B (omit `Frozen*` on custom CSVs).
- **Next Actions**:
  1. Bryan: decide `WR-09` and `WR-07`/`WR-G02` options.
  2. Claude Code: execute Groups A–E per `audits/v0.9-whole-repo/WholeRepo-Claude-Remediation-Handoff.md`.
  3. Gemini verify + ChatGPT closure audit -> Bryan authorizes `v0.9.0` release.
