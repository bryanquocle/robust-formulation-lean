# Robust Food Formulation in Lean 4 (`robust-formulation-lean`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25260307.svg)](https://doi.org/10.5281/zenodo.25260307)

**`v0.8.1`** — A formally verified robust optimization and certificate-checking kernel in core **Lean 4 (`v4.36.0`, zero Mathlib)** for food formulation, standardization, nutrition labeling, and emergency ration design under supplier Certificate of Analysis (COA) variability, scale/hopper weighing tolerances, universal dietary fiber-energy uncertainty, and individual portion heterogeneity.

Rather than trusting floating-point LP solver output or opaque heuristics, an untrusted Python/HiGHS solver finds candidate formulations, dual multipliers, and Farkas infeasibility rays, reconstructs **exact rational (`Rat`) certificates**, and submits them to Lean 4's kernel (`decide +kernel`). Every accepted batch sheet carries a machine-checked universal proof over the entire modeled polytope—every admissible ingredient lot, trace assay, weighing error box, fiber-energy factor, and portion-size deviation simultaneously.

---

## Verification & Release Snapshot (`v0.8.1`)

| Metric | Verified Result | Notes |
| :--- | :--- | :--- |
| **Lean 4 Kernel & Core** | **`v4.36.0`**, zero Mathlib | `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `ofReduceBool` |
| **Build & Axiom Audit** | `62` jobs (`0` warnings), **`1,059` theorems** | Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) |
| **Category-Independent Engine** | [`SlabCore.lean`](RobustFormulation/SlabCore.lean) (`291` lines) | Untouched across all four regulatory domains (`29` Lean modules + root) |
| **Exact Benchmarks (`ε = 0`)** | **`58` kernel-checked targets** | `12` Meat + `8` Dairy + `10` CPG + `19` Biosecurity + `9` Operational Guardbands |
| **Python Suite & Determinism** | **`172/172` tests (`0` skips)** | `7/7` witness modules regenerate byte-identically from CSVs |
| **Adversarial Audits Closed** | **Phases 2–8.1** | Three-agent Gate 3 audits + remediation logs in [`audits/`](audits/) |

---

## Four Verified Domains & Headline Benchmarks

All objective values are **exact kernel-checked rationals (`ε = 0`)** in `USD/kg` (Phases 1–7) or `USD/person-day` (Phases 8–8.1):

| Domain & Regulatory Basis | Module & Benchmarks | Key Exact Results |
| :--- | :--- | :--- |
| **USDA FSIS Cooked Sausage**<br>[`9 CFR 319.180`](https://www.ecfr.gov/current/title-9/section-319.180), [`318.22`](https://www.ecfr.gov/current/title-9/section-318.22) *(Phases 1–5)* | [`BoxRobust.lean`](RobustFormulation/BoxRobust.lean), [`CoupledSimplex.lean`](RobustFormulation/CoupledSimplex.lean), [`ResidualSlab.lean`](RobustFormulation/ResidualSlab.lean), [`OperationalMargins.lean`](RobustFormulation/OperationalMargins.lean)<br>(`12` benchmarks) | Nominal: `25014841/8125000` (`3.078750`)<br>Box: `75400032293/20200000000` (`3.732675`)<br>Coupled: `2319860921/650000000` (`3.569017`)<br>Residual Slab: `230823137157/64675000000` (`3.568970`)<br>Guardbanded `0.1 kg` Sheet: `372977/100000` (`3.729770`) |
| **FDA Grade A Dairy Standardization**<br>[`21 CFR 131.110`](https://www.ecfr.gov/current/title-21/section-131.110) *(Phase 6)* | [`DairyStandardization.lean`](RobustFormulation/DairyStandardization.lean)<br>(`8` benchmarks) | Nominal: `115159/254450` (`0.452580`)<br>Box: `36637127/75256000` (`0.486833`)<br>Slab: `7153/15300` (`0.467516`)<br>`10,000 kg` `1 kg` Silo Sheet: `58567/125000` (`0.468536`) |
| **FDA CPG Nutrition Labeling**<br>[`21 CFR 101.9`](https://www.ecfr.gov/current/title-21/section-101.9), `101.12`, `101.54` *(Phase 7)* | [`CpgLabeling.lean`](RobustFormulation/CpgLabeling.lean)<br>(`10` benchmarks) | Nominal: `852307/380000` (`2.242913`)<br>Box: `8435529/3595000` (`2.346461`)<br>Slab: `2111917/907200` (`2.327951`)<br>`500 kg` `0.1 kg` Bar Sheet: `119137/50000` (`2.382740`)<br>Tight `110 kcal`: Box infeasible, Slab `9915709/3546250` |
| **Humanitarian Biosecurity Ration & Track E Operational Guardbands**<br>Sphere Handbook 2018, FDA CPG 555.400 / DON, JECFA 72nd, FAO FNP 77 *(Phases 8–8.1)* | [`BiosecurityRation.lean`](RobustFormulation/BiosecurityRation.lean), [`BioOperational.lean`](RobustFormulation/BioOperational.lean)<br>(`19 + 9 = 28` benchmarks) | Sphere `550 ug` Slab: `71587451082/157828394125` (`0.453578`)<br>Universal Fiber `[0, 2000]` Slab: `70956914784/153820375375` (`0.461297`)<br>Baseline `±2%` Cliff: Farkas `.infeasible` (`1.785%` exact root)<br>Resilient `±5%` Slab: `156609901651393/312595899962500` (`0.500998`)<br>Rescue `±10%` Cliff: Farkas `.infeasible` (`9.860%` exact root)<br>Guardbanded `600.7 kg` Depot Sheet: `277229/500000` (`0.554458`; survives unbuffered Sphere `±5%` up to `±6.13%` portions & `3.26x` scale tolerances) |

---

## Architecture & Repository Layout

Every domain module is **import-isolated** (verified by unit tests): domain layers import [`SlabCore.lean`](RobustFormulation/SlabCore.lean) and [`Checker.lean`](RobustFormulation/Checker.lean), never cross-importing other domains or generated witnesses. Physical batch-sheet validators enforce three progressive binding tiers: **Tier 1** (generic limits & custom ingredients), **Tier 2** (designated regulatory profile, canonical roles, trimmed distinct names, discrete scale grid), and **Tier 3** (frozen benchmark contract).

```text
robust-formulation-lean/
├── RobustFormulation.lean                # Root library export (29 submodules)
├── RobustFormulation/
│   ├── SlabCore.lean                     # 291-line signed-Lagrangian polytope extrema engine
│   ├── Certificates.lean / Checker.lean / Types.lean
│   ├── BoxRobust.lean / RobustLP.lean / CoupledSimplex.lean / ResidualSlab.lean / OperationalMargins.lean
│   ├── DairyStandardization.lean
│   ├── CpgLabeling.lean
│   ├── BiosecurityRation.lean / BioOperational.lean
│   ├── Witnesses.lean, Phase{4,5,6,7,8,8_1}Witnesses.lean
│   ├── Phase{2,3,4,5,6,7,8,8_1}Regressions.lean
│   └── AxiomAudit.lean                   # 1,059 #print axioms declarations
├── python/
│   ├── solve_and_emit.py                 # SciPy/HiGHS LP -> exact rational certificate & Lean emitter
│   └── test_solve_and_emit.py            # 172 unit & 7-file byte-identity tests
├── data/                                 # 5 synthetic COA / commodity benchmark CSVs
├── audits/phase-{2..8-1}/                # Adversarial counterexamples, Gate 3 adjudications & handoffs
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

All datasets in [`data/`](data/) are **synthetic benchmark specifications** constructed for formal verification research, not empirical factory COA distributions or commercial legal advice.

---

## Quickstart & Independent Reproduction

Requires **Lean `v4.36.0`** (via `elan`) and **Python `3.9+` with `scipy` / `numpy`** for LP witness regeneration (Lean verification alone requires zero Python).

```bash
# 1. Build all 29 Lean modules (62 jobs, 0 warnings)
lake build

# 2. Verify all 1,059 theorems depend only on standard axioms
lake env lean RobustFormulation/AxiomAudit.lean

# 3. Run Python preflight, LP parity, and 7-file byte-identity regeneration tests (172/172)
python -m unittest python/test_solve_and_emit.py
```

See [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for Windows PowerShell commands, historical attack replay checks (`Phase5..8_1Attack.lean`), CLI `--emit*` flags, and full SHA-256 checksums for all 5 CSV datasets and 7 generated witness modules.

---

## Citation & License

- **License:** [Apache-2.0](LICENSE) (`Copyright 2026 Bryan Quoc Le, Mendocino Food Consulting LLC`).
- **Citation:** Le, B. Q. (2026). *robust-formulation-lean: Formally Verified Robust Food Formulation in Lean 4*. Zenodo. [doi:10.5281/zenodo.25260307](https://doi.org/10.5281/zenodo.25260307) (all versions; v0.8.1 is [10.5281/zenodo.25260308](https://doi.org/10.5281/zenodo.25260308)). See also [`CITATION.cff`](CITATION.cff).

## Acknowledgments

This project was built with three AI models in fixed roles. Bryan Quoc Le directed the work and is responsible for its contents.

- **Gemini (Google DeepMind): Architect.** Wrote the phase specifications and adjudicated each audit gate.
- **ChatGPT (OpenAI): Adversary.** Red-teamed each phase. The attack replays in [`audits/`](audits/) come from these rounds.
- **Claude (Anthropic): Implementer.** Wrote the Lean and Python code and the remediations (credited in commit `Co-Authored-By` lines).

The models are credited as tools, not authors. The full audit trail for every phase is in [`audits/`](audits/).
