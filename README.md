# Robust Food Formulation in Lean 4

Formally verified food formulation under supplier Certificate of Analysis (COA) ingredient variability, anchored on USDA FSIS cooked sausage limits (`9 CFR 319.180`).

## Repository Layout

```text
robust-formulation-lean/
├── AGENTS.md                 # Shared operating rules for Claude, Gemini, ChatGPT
├── CLAUDE.md                 # Claude Code entry point
├── SPEC.md                   # Frozen mathematical & regulatory contract
├── STATE.md                  # Current phase, build status, next 3 actions (<60 lines)
├── DECISIONS.md              # Append-only dated design & audit log
├── data/                     # COA ingredient interval CSV
├── RobustFormulation/        # Core Lean 4 verification modules (zero Mathlib)
├── python/                   # HiGHS solver -> Lean Rat certificate emitter
└── scripts/                  # Clipboard bundler for ChatGPT red-teaming
```

## Quickstart

```powershell
# 1. Build Lean 4 library and run axiom audit
lake build

# 2. Validate ingredient COA CSV intervals
python python/solve_and_emit.py --validate-csv

# 3. Bundle context to clipboard for ChatGPT review
.\scripts\pack_context.ps1 RobustFormulation\Checker.lean
```

## Multi-Agent Handoff Loop

1. **Claude** implements `.lean` proofs / Python emitters $\to$ runs `lake build` $\to$ updates `STATE.md` $\to$ commits.
2. **Gemini** reviews `git diff HEAD~1` against `SPEC.md` and `#print axioms` $\to$ logs audit notes in `DECISIONS.md`.
3. **ChatGPT** red-teams isolated lemmas or regulatory phrasing via `.\scripts\pack_context.ps1` $\to$ accepted notes logged in `DECISIONS.md`.
