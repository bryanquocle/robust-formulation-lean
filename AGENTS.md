# Multi-Agent Operating Rules

1. **Start every session** by reading `SPEC.md`, `STATE.md`, and the bottom of `DECISIONS.md`.
2. **Protect the spec:** Never weaken a theorem in `SPEC.md`, introduce `sorry`, or add non-standard axioms without explicit user approval logged in `DECISIONS.md`.
3. **Keep `STATE.md` under 60 lines:** Overwrite the current snapshot cleanly each session; never append history indefinitely.
4. **End every coding session cleanly:** Run `lake build`, verify `#print axioms` output has zero `sorry`s, update `STATE.md`, and create a small focused Git commit.
5. **Scope guard:** Do not build dashboards, QMS databases, Mathlib bloat, or multi-layer platform scaffolding (`TerraOS-Verify`) until Phases 2–3 compile and pass all three witnesses.
6. **Workspace hygiene:** Never move the live `.lake/` build tree into OneDrive.
