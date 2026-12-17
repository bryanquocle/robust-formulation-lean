# Changelog

All notable changes to `robust-formulation-lean` are recorded here. The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/).

## [0.9.0] — prepared in Step 6A; release tag and date to be set at Step 6C

Verified production commit `9ea9d16`. Concept DOI [10.5281/zenodo.25260307](https://doi.org/10.5281/zenodo.25260307); the `v0.9.0` version DOI will be added after its Zenodo deposit.

### Baseline
- Builds on `v0.8.1` (`ac1ff24`, docs `52104de`, governance record `26cb180`). All earlier checks still pass: no regressions in build, axiom audit, attack replays, or Python tests.
- Phases 1–8.1 are frozen. `SlabCore.lean` (`291` lines) is untouched, and the `7/7` Phases 1–8.1 witness modules and `5` input CSVs are byte-identical to `v0.8.1`.

### Added — Domain 5: allergen cross-contact, rework genealogy and line scheduling (Phase 9)
- `RobustFormulation/AllergenGraph.lean`, a second independent Lean kernel with `0` imports (it does not use `SlabCore`), plus `Phase9Regressions.lean` and the generated `Phase9Witnesses.lean`.
- `python/allergen_verify.py`, a stdlib-only Python mirror and `--emit-phase9` witness emitter, over the synthetic `data/allergen_skus.csv`.
- **Regulatory scope:** Major allergens under `21 U.S.C. § 343(w)`, including FASTER Act sesame and the `12` tree nuts in FDA Guidance Edition 5. Coconut is excluded and handled as an ordinary ingredient under `21 CFR § 101.4`. Protein derivatives, highly refined oils exempt under `21 U.S.C. § 321(qq)(2)`, and non-US allergen lists are outside the trusted computing base.
- **Epistemic separation:** Lots of unknown composition fail closed (`.unknown`). Equipment state keeps `unmitigatedResidue`, `possibleCrossContactResidue`, `belowLODHistory` and `exposedUnknown` apart. A dry brush or a failed swab leaves residue in place.
- **Wash bounds:** `antichain_wash_lower_bound` proves `changeoverWashCount ≥ K.length - 1` for any antichain `K` of mutually incompatible runs. `nineBit_false_zero_wash_separation` shows that a 9-bit category mask would wrongly allow a zero-wash schedule. Exact witnesses cover `7` benchmark families (`B1–B7`).
- `scripts/ci_audit.py` (`scan`, `axioms`, `attacks`), `scripts/axiom_audit.lean`, `scripts/attack_manifest.json` and `python/test_ci_audit.py`, all wired into CI.

### Changed — whole-package audit remediation (`WR-01`–`WR-13`, `WR-G01`–`WR-G03`)
- **`WR-01`:** `checkCombinedAcyclic` checks same-line order and cross-line rework together. `checkCombinedAcyclic_sound` proves `CombinedCausalOrder runs`, a time function (`∃ t`) that strictly increases along both edge kinds. The check is wired into `checkScheduleInputsValid`.
- **Bryan Decision 1 (`WR-09`):** On every run satisfying the modeled `RunCompliant` predicate, the "Contains" statement equals the effective direct allergens as a set, and "Contains" and "May contain" are disjoint (`runCompliant_label_exact`, `runCompliant_label_pal_disjoint`). Cross-contact safety stays independent of both labels.
- **Bryan Decision 2 (`WR-07`/`WR-G02`, Option A):** For a custom CSV, Phases 6–9 emit `canonical<Data>` constants for the frozen evaluators plus `Custom*` twins bound to the caller's rows. Emission fails closed: renderers raise before writing when a custom CSV breaks an exact-domain or deployability claim the template asserts.
- **`WR-02`:** Strict exact-rational LP records with shape checks.
- **`WR-03` + `WR-G03`:** Phase 5–7 inputs are materialized once.
- **`WR-13`:** Frozen module constants.
- **`WR-04`:** The multi-output CLI validates every input and renders every file before writing, rejects duplicate targets, and replaces each file atomically (`mkstemp` + `os.replace`). Writes are atomic per file, not transactional across files: an OS crash mid-way through several replacements can leave a mix of old and new files.
- **`WR-05` + `WR-G01`:** Single-pass template filling with exact placeholder sets. Provenance reads "CUSTOM CSV" unless the input bytes equal the canonical file.
- **`WR-06`:** Lean doc-comment sanitizer for emitted text.
- **`WR-10`:** `AxiomAudit.lean` grows from `1,246` to `1,349` explicit public theorems: `84` backlog theorems plus `19` new Group A/D theorems. The whole compiled environment holds `3,792` theorem constants, all on standard axioms only, with `0` `axiom` declarations.
- **`WR-11`:** A lexer-aware banned-construct scan, plus a manifest that pins the exit code and exact error lines of all `9` historical attack files. No attack file was edited.
- **`WR-08`:** The greedy wash scheduler tracks possible cross-contact and labels runs exactly as `palWitness` does. `optimal_single_line_schedule` returning `None` is documented as a search miss, not proven infeasibility.
- **`WR-12`:** The B7 milk docstring now says the schedule "passes the modeled schedule checks under the stated wash assumptions".
- **`P9-GATE3-R01`:** `palWitness` gives a constructive "May contain" witness, so runs satisfying the modeled `RunCompliant` predicate never deadlock on precautionary labeling.

### Scope and interpretation
- A `.verified` verdict means the modeled constraints hold under the stated assumptions. It is not a compliance determination under the FDCA, FALCPA, the FASTER Act, `21 CFR § 117.135`, USDA FSIS rules or `21 CFR § 101.9`, and not an FDA or USDA approval, certification or safe harbor.
- Voluntary FDA precautionary labeling (Edition 5, D.11–D.15), the stricter house "May contain" policy modeled here, and `21 CFR § 117.135` preventive controls are kept distinct. `Line_B` is dedicated by schedule, not physically segregated. A below-LOD swab is modeled sanitation, not proof of physical absence.
- Lean proves the kernel and the emitted certificates. The Python code and SciPy/HiGHS are tested, not formally verified.

### Counts
- `lake build`: `68` jobs, `0` warnings. `33` Lean files (root + `32` submodules), `0` banned constructs.
- `1,349` explicit public theorems audited (`1,246 + 84 + 19`). Separately, `3,792` compiled theorem constants, all on standard axioms only.
- Benchmarks: `58` exact Phases 1–8.1 LP / guardband targets (unchanged), plus `7` Phase 9 discrete benchmark families (`B1–B7`), counted separately.
- Python: `291/291` tests (`197` + `79` + `15`), `0` skips.
- `9/9` attack replays match the manifest. `8/8` witness modules byte-identical. `6` CSVs.
- `16` whole-package findings closed (`WR-01`–`WR-13`, `WR-G01`–`WR-G03`).

## [0.8.1] — 2026-12-15

DOI [10.5281/zenodo.25260308](https://doi.org/10.5281/zenodo.25260308) (concept [10.5281/zenodo.25260307](https://doi.org/10.5281/zenodo.25260307)).

- First public release: four domains (USDA meat, FDA dairy, FDA CPG labeling, Sphere 2018 biosecurity rations) on the `SlabCore.lean` kernel.
- `62` jobs, `1,059` audited theorems, `58` exact benchmarks, `172` Python tests, `7` witness modules, `5` CSVs.
- Apache-2.0 license, `CITATION.cff`, Zenodo metadata, CI and reproducibility manifest.
