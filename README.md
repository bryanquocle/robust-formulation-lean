# Robust Food Formulation in Lean 4 (`robust-formulation-lean`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25260307.svg)](https://doi.org/10.5281/zenodo.25260307)

**`v0.9.0`** — A formally verified robust optimization and certificate-checking library in core **Lean 4 (`v4.36.0`, zero Mathlib)** for food formulation, standardization, nutrition labeling, and emergency ration design under supplier Certificate of Analysis (COA) variability, scale/hopper weighing tolerances, universal dietary fiber-energy uncertainty, and individual portion heterogeneity, plus a separate discrete kernel for allergen labeling, rework genealogy, and production-line changeover scheduling.

Rather than trusting floating-point LP solver output or opaque heuristics, an untrusted Python/HiGHS solver finds candidate formulations, dual multipliers, and Farkas infeasibility rays, reconstructs **exact rational (`Rat`) certificates**, and submits them to Lean 4's kernel (`decide +kernel`). Every accepted batch sheet carries a machine-checked universal proof over the entire modeled polytope—every admissible ingredient lot, trace assay, weighing error box, fiber-energy factor, and portion-size deviation simultaneously.

---

## Verification & Release Snapshot (`v0.9.0`)

| Metric | Verified Result | Notes |
| :--- | :--- | :--- |
| **Lean 4 Kernel & Core** | **`v4.36.0`**, zero Mathlib | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `ofReduceBool` |
| **Build** | `68` jobs (`0` warnings) | `33` Lean files scanned (root + `32` submodules), `0` banned constructs |
| **Axiom Audit** | **`1,349` explicit public theorems**, all listed in [`AxiomAudit.lean`](RobustFormulation/AxiomAudit.lean) | Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Separately, the whole compiled environment holds `3,792` theorem constants under `RobustFormulation.*` (explicit theorems plus `Prop` projections and compiler-generated lemmas), `0` `axiom` declarations |
| **Two Independent Kernels** | [`SlabCore.lean`](RobustFormulation/SlabCore.lean) (`291` lines) + [`AllergenGraph.lean`](RobustFormulation/AllergenGraph.lean) (`0` imports) | `SlabCore` untouched across the four numerical domains; `AllergenGraph` carries the discrete allergen domain |
| **Phases 1–8.1 Exact Benchmarks (`ε = 0`)** | **`58` kernel-checked LP / guardband targets** | `12` Meat + `8` Dairy + `10` CPG + `19` Biosecurity + `9` Operational Guardbands |
| **Phase 9 Allergen Benchmarks** | **`7` discrete benchmark families (`B1–B7`)** | Scheduling, rework, labeling and wash-bound witnesses; counted separately from the `58` LP targets |
| **Python Suite & Determinism** | **`291/291` tests (`0` skips)** | `197` + `79` + `15`; `8/8` witness modules regenerate byte-identically |
| **Adversarial Audits Closed** | **Phases 2–9 + whole-package audit** | `9/9` attack replays pinned in [`scripts/attack_manifest.json`](scripts/attack_manifest.json); `16` whole-package findings closed (`WR-01`–`WR-13`, `WR-G01`–`WR-G03`) |

---

## Five Verified Domains (Two Independent Kernels) & Headline Benchmarks

Domains 1–4 run on `SlabCore`. All their objective values are **exact kernel-checked rationals (`ε = 0`)** in `USD/kg` (Phases 1–7) or `USD/person-day` (Phases 8–8.1):

| Domain & Regulatory Basis | Module & Benchmarks | Key Exact Results |
| :--- | :--- | :--- |
| **USDA FSIS Cooked Sausage**<br>[`9 CFR 319.180`](https://www.ecfr.gov/current/title-9/section-319.180), [`318.22`](https://www.ecfr.gov/current/title-9/section-318.22) *(Phases 1–5)* | [`BoxRobust.lean`](RobustFormulation/BoxRobust.lean), [`CoupledSimplex.lean`](RobustFormulation/CoupledSimplex.lean), [`ResidualSlab.lean`](RobustFormulation/ResidualSlab.lean), [`OperationalMargins.lean`](RobustFormulation/OperationalMargins.lean)<br>(`12` benchmarks) | Nominal: `25014841/8125000` (`3.078750`)<br>Box: `75400032293/20200000000` (`3.732675`)<br>Coupled: `2319860921/650000000` (`3.569017`)<br>Residual Slab: `230823137157/64675000000` (`3.568970`)<br>Guardbanded `0.1 kg` Sheet: `372977/100000` (`3.729770`) |
| **FDA Grade A Dairy Standardization**<br>[`21 CFR 131.110`](https://www.ecfr.gov/current/title-21/section-131.110) *(Phase 6)* | [`DairyStandardization.lean`](RobustFormulation/DairyStandardization.lean)<br>(`8` benchmarks) | Nominal: `115159/254450` (`0.452580`)<br>Box: `36637127/75256000` (`0.486833`)<br>Slab: `7153/15300` (`0.467516`)<br>`10,000 kg` `1 kg` Silo Sheet: `58567/125000` (`0.468536`) |
| **FDA CPG Nutrition Labeling**<br>[`21 CFR 101.9`](https://www.ecfr.gov/current/title-21/section-101.9), `101.12`, `101.54` *(Phase 7)* | [`CpgLabeling.lean`](RobustFormulation/CpgLabeling.lean)<br>(`10` benchmarks) | Nominal: `852307/380000` (`2.242913`)<br>Box: `8435529/3595000` (`2.346461`)<br>Slab: `2111917/907200` (`2.327951`)<br>`500 kg` `0.1 kg` Bar Sheet: `119137/50000` (`2.382740`)<br>Tight `110 kcal`: Box infeasible, Slab `9915709/3546250` |
| **Humanitarian Biosecurity Ration & Track E Operational Guardbands**<br>Sphere Handbook 2018, FDA CPG 555.400 / DON, JECFA 72nd, FAO FNP 77 *(Phases 8–8.1)* | [`BiosecurityRation.lean`](RobustFormulation/BiosecurityRation.lean), [`BioOperational.lean`](RobustFormulation/BioOperational.lean)<br>(`19 + 9 = 28` benchmarks) | Sphere `550 ug` Slab: `71587451082/157828394125` (`0.453578`)<br>Universal Fiber `[0, 2000]` Slab: `70956914784/153820375375` (`0.461297`)<br>Baseline `±2%` Cliff: Farkas `.infeasible` (`1.785%` exact root)<br>Resilient `±5%` Slab: `156609901651393/312595899962500` (`0.500998`)<br>Rescue `±10%` Cliff: Farkas `.infeasible` (`9.860%` exact root)<br>Guardbanded `600.7 kg` Depot Sheet: `277229/500000` (`0.554458`; survives unbuffered Sphere `±5%` up to `±6.13%` portions & `3.26x` scale tolerances) |

### 5. Allergen Cross-Contact, Rework Genealogy & Line Scheduling (Phase 9 — `AllergenGraph`)

A separate discrete kernel, [`AllergenGraph.lean`](RobustFormulation/AllergenGraph.lean) (`0` imports), with a stdlib-only Python mirror ([`python/allergen_verify.py`](python/allergen_verify.py)) over [`data/allergen_skus.csv`](data/allergen_skus.csv). It does not use `SlabCore`.

- **Allergen model:** `21 U.S.C. § 343(w)` major allergens, including FASTER Act sesame and the `12` tree nuts recognized in FDA Guidance Edition 5 (coconut is excluded and handled as an ordinary ingredient under `21 CFR § 101.4`). Lots of unknown composition fail closed (`.unknown`).
- **Rework genealogy:** Transitive rework carry-in over a validated DAG, plus combined same-line order and cross-line rework acyclicity (`checkCombinedAcyclic`, proved sound as a constructive causal order, `WR-01`).
- **Equipment state:** `unmitigatedResidue`, `possibleCrossContactResidue`, `belowLODHistory` and `exposedUnknown` are kept apart; a dry brush or failed swab leaves residue in place. These model the preventive-control logic of `21 CFR § 117.135`; they do not replace a facility's hazard analysis.
- **Labeling (Bryan Decision 1, `WR-09`):** The "Contains" statement equals the effective direct allergens as a set, and no allergen appears in both "Contains" and "May contain". Cross-contact safety is checked independently of both labels.
- **Conservative house policy:** `Line_B` is modeled as major-allergen-free by schedule dedication (not validated physical segregation), and unresolved possible exposure carries a "May contain" statement.
- **Wash bounds:** The general `antichain_wash_lower_bound` (`changeoverWashCount ≥ K.length - 1`) and exact witnesses across `7` benchmark families (`B1–B7`).

---

## Architecture & Repository Layout

Every domain module is **import-isolated** (verified by unit tests): the four numerical domain layers import [`SlabCore.lean`](RobustFormulation/SlabCore.lean) and [`Checker.lean`](RobustFormulation/Checker.lean), never cross-importing other domains or generated witnesses, and [`AllergenGraph.lean`](RobustFormulation/AllergenGraph.lean) imports nothing. Physical batch-sheet validators enforce three progressive binding tiers: **Tier 1** (generic limits & custom ingredients), **Tier 2** (designated regulatory profile, canonical roles, trimmed distinct names, discrete scale grid), and **Tier 3** (frozen benchmark contract).

```text
robust-formulation-lean/
├── RobustFormulation.lean                # Root library export (32 submodules)
├── RobustFormulation/
│   ├── SlabCore.lean                     # 291-line signed-Lagrangian polytope extrema engine
│   ├── Certificates.lean / Checker.lean / Types.lean
│   ├── BoxRobust.lean / RobustLP.lean / CoupledSimplex.lean / ResidualSlab.lean / OperationalMargins.lean
│   ├── DairyStandardization.lean
│   ├── CpgLabeling.lean
│   ├── BiosecurityRation.lean / BioOperational.lean
│   ├── AllergenGraph.lean                # Phase 9 discrete allergen kernel (0 imports)
│   ├── Witnesses.lean, Phase{4,5,6,7,8,8_1,9}Witnesses.lean
│   ├── Phase{2,3,4,5,6,7,8,8_1,9}Regressions.lean
│   └── AxiomAudit.lean                   # 1,349 #print axioms declarations
├── python/
│   ├── solve_and_emit.py                 # SciPy/HiGHS LP -> exact rational certificate & Lean emitter
│   ├── test_solve_and_emit.py            # 197 unit & 7-file byte-identity tests
│   ├── allergen_verify.py                # Stdlib-only Phase 9 mirror & Phase9Witnesses emitter
│   ├── test_allergen_verify.py           # 79 tests incl. Phase9Witnesses byte identity
│   └── test_ci_audit.py                  # 15 tests for the CI audit scripts
├── scripts/
│   ├── axiom_audit.lean                  # Whole-environment axiom audit (all compiled theorems)
│   ├── ci_audit.py                       # Lexer-aware scan, AxiomAudit set equality, attack replay
│   └── attack_manifest.json              # Expected exit code & error lines for 9 attack files
├── data/                                 # 6 synthetic benchmark CSVs (5 formulation/ration + allergen SKUs)
├── audits/phase-{2..9}/, audits/v0.9-whole-repo/  # Adversarial counterexamples, adjudications & handoffs
├── SPEC.md                               # Frozen domain equations & benchmark contracts
├── REPRODUCIBILITY.md                    # Exact reproduction protocol & full SHA-256 manifest
├── DECISIONS.md / STATE.md               # Append-only governance & milestone state
├── CITATION.cff / .zenodo.json / LICENSE # Apache-2.0 open-science release metadata
```

---

## Trusted Computing Base (TCB) & Explicit Exclusions

Formal verification proves that the conclusions follow mathematically from the encoded specifications and input intervals. Physical correctness and legal/regulatory release always require external domain controls:

| Verification Layer | Proved by Lean 4 Kernel | Trusted / External Validation Required |
| :--- | :--- | :--- |
| **Mathematical LP Optimality & Farkas** | Weak duality (`ε = 0`), primal/dual feasibility, exact Farkas rays | None for the encoded `Rat` LP (HiGHS is untrusted) |
| **Compositional & Scale Robustness** | Simultaneous satisfaction across COA slabs, `±Pτ` depot boxes, `[0, fibMax]` fiber, `±δ_p` portions | COA assay honesty, bulk lot sampling variance, scale calibration |
| **Physical Batch Homogeneity** | Portion arithmetic assumes uniform `α / P` scaling of one blended batch | Mixer validation & premix segregation/demixing checks |
| **Analytical & Biological Assays** | Available-carbohydrate separation (`avail_carb` vs `fiber`), gross lysine, moisture bounds | FAO FNP 77 Ch. 2 lab carb assay; DIAAS/PDCAAS, `a_w` shelf life, cooking retention |
| **Regulatory & Humanitarian Scope** | Exact inequalities matching encoded FSIS, FDA, and Sphere 2018 planning parameters | Sphere 2018 is voluntary planning guidance; clinical/vulnerable groups, `3/15-Ac-DON` & `DON-3-G` screening, full FDA label review |
| **Allergen Labeling & Scheduling (Phase 9)** | Modeled declaration, label consistency, rework carry-in, residue states, changeover wash bounds | BOM/COA accuracy; physical line segregation; analytical swab sampling and LOD suitability; protein derivatives (e.g. `sodium_caseinate`, `tahini`), highly refined oil exemptions (`21 U.S.C. § 321(qq)(2)`) and non-US allergen lists are outside the model |
| **Python Runtime** | Not verified by Lean: solver output is re-checked as exact certificates | `solve_and_emit.py`, `allergen_verify.py` and SciPy/HiGHS are tested (`291` tests), not formally verified |

What a verdict means, and does not mean:

- **Modeled, not legal, compliance.** A `.verified` verdict (`Verdict` or `AllergenVerdict`) means the encoded constraints hold under the stated assumptions. It is not a compliance determination under the FDCA, FALCPA, the FASTER Act, FSMA (`21 CFR § 117.135`), USDA FSIS rules or `21 CFR § 101.9`, and it is not an FDA or USDA approval, certification or safe harbor.
- **Three senses of precautionary labeling.** Voluntary FDA "May contain" labeling (Guidance Edition 5, D.11–D.15, non-binding), the stricter internal house policy modeled here (`unresolvedPossibleExposure ⊆ palDeclared`), and a facility's own `21 CFR § 117.135` hazard analysis and preventive controls are different things; a "May contain" statement is not proof of physical risk control.
- **Modeled sanitation is not trace absence.** A passing wet wash with `swabBelowLOD = true` moves residue into `belowLODHistory`; it does not show that no allergen molecules remain or that the swab method's LOD is adequate.
- **Major vs. non-major declaration.** `§ 343(w)` major-allergen declaration and `21 CFR § 101.4` ordinary ingredient naming (e.g. coconut) are modeled separately.
- **Proven infeasibility vs. search miss.** Farkas rays and the antichain bound prove infeasibility (`.infeasible`). `optimal_single_line_schedule` returning `None` only means the heuristic search found no schedule; it proves nothing.
- **Per-file atomic writes (`WR-04`).** The multi-output CLI validates every input and renders every file in memory before writing, rejects duplicate targets, and replaces each file atomically (`mkstemp` + `os.replace`). A failure before writing leaves existing files untouched, but an OS crash mid-way through several replacements can leave some files updated and others not; there is no multi-file rollback.

All datasets in [`data/`](data/) are **synthetic benchmark specifications** constructed for formal verification research, not empirical factory COA distributions or commercial legal advice.

---

## Quickstart & Independent Reproduction

Requires **Lean `v4.36.0`** (via `elan`) and **Python `3.9+` with `scipy` / `numpy`** for LP witness regeneration (Lean verification alone requires zero Python).

```bash
# 1. Build the library (68 jobs, 0 warnings)
lake build

# 2. Banned-construct scan, whole-environment axiom audit, and 9 attack replays
python scripts/ci_audit.py scan      # 33 Lean files, 0 banned constructs
python scripts/ci_audit.py axioms    # 1,349/1,349 explicit theorems audited; 3,792 compiled theorems, standard axioms only
python scripts/ci_audit.py attacks   # 9/9 attack files match scripts/attack_manifest.json

# 3. Python suites (291/291), including byte-identical regeneration of all 8 witness modules
python -m unittest python/test_solve_and_emit.py   # 197 tests
python -m unittest python/test_allergen_verify.py  # 79 tests
python -m unittest python/test_ci_audit.py         # 15 tests
```

See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for Windows PowerShell commands, the `--emit*` and `--emit-phase9` regeneration commands, and SHA-256 checksums for all 6 CSV datasets and 8 generated witness modules.

---

## Citation & License

- **License:** [Apache-2.0](LICENSE) (`Copyright 2026 Bryan Quoc Le, Mendocino Food Consulting LLC`).
- **Citation:** Le, B. Q. (2026). *robust-formulation-lean: Formally Verified Robust Food Formulation in Lean 4*. Zenodo. [doi:10.5281/zenodo.25260307](https://doi.org/10.5281/zenodo.25260307) (concept DOI, all versions; v0.9.0 is [10.5281/zenodo.25312254](https://doi.org/10.5281/zenodo.25312254); v0.8.1 is [10.5281/zenodo.25260308](https://doi.org/10.5281/zenodo.25260308)). See also [`CITATION.cff`](CITATION.cff) and [`CHANGELOG.md`](CHANGELOG.md).

## Acknowledgments

This project was built with three AI models in fixed roles. Bryan Quoc Le directed the work and is responsible for its contents.

- **Gemini (Google DeepMind): Architect.** Wrote the phase specifications and adjudicated each audit gate.
- **ChatGPT (OpenAI): Adversary.** Red-teamed each phase. The attack replays in [`audits/`](audits/) come from these rounds.
- **Claude (Anthropic): Implementer.** Wrote the Lean and Python code and the remediations (credited in commit `Co-Authored-By` lines).

For `v0.9.0`, the whole package went through one more adversarial round: ChatGPT audited it, Gemini adjudicated the findings, Claude remediated them, and both Gemini and ChatGPT verified closure (`audits/v0.9-whole-repo/`).

The models are credited as tools, not authors. The full audit trail for every phase is in [`audits/`](audits/).
