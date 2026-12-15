# Phase 4 Gate 3 audit handoff

14 December 2026 · Baseline `01a5ee8` · Lean 4.36.0 · Pending Gemini dispositions

The exact coupled optimum and published premium reproduced. P4-01 is an input-validation defect. P4-02 and P4-03 concern the scope of the certified recipe and comparison. P4-04 through P4-06 identify model boundaries. P4-07 is additional evidence for Case C.

## Replay before remediation

From the repository root on this handoff commit, run both commands. The audit file is outside the default build.

```powershell
lake build
lake env lean audits/phase-4/Phase4Attack.lean
```

[Phase4Attack.lean](Phase4Attack.lean) records the old behavior, including undesirable verdicts. A successful replay reproduces that behavior. Preserve this file as historical evidence, and put accepted regression expectations in the active test suite. After fixes, replay the historical file against the handoff revision. References below use C for CoupledSimplex.lean, W for Phase4Witnesses.lean and R for Phase4Regressions.lean at the baseline. See [SPEC §7](../../SPEC.md) and the [original implementation handoff](Phase4-Spec-and-Handoff.md).

## High priority

### P4-01 · Weight-vector length bypass

C 479–486, Certificates.lean 16, RobustLP.lean 18–20. Replay lines 5–13.

Appending −1 to the six valid weights gives a seven-entry vector summing to zero. The verdict API returns verified with ings and infeasible with widened. The optimality checker rejects the extra entry. Moving pork to the end and submitting just [0.968, 0, 0, 0.017, 0.015] also verifies. Vec.ofList zero-fills missing coordinates and blendOf discards extras before validation.

**Acceptance:** Require exact length before projection. Both malformed lengths must give invalid, including with a valid ray. Retain six-entry positive controls for verified and infeasible. Check an extra zero as well as a negative tail.

### P4-02 · Displayed weights lose the guarantee

W 20–24 and 55–71, C 335–360. Replay lines 22–37 and 53–60.

The displayed percentages [40.2, 33.0, 22.0, 1.76, 1.55, 1.50] sum to 100.01%. Reducing water to 21.99% gives a valid unit batch but an indeterminate verdict. A coupled lot with 1% residual in each meat gives raw fat 0.264054. Dividing by 0.88 gives 30.006136%, above the modeled 30% ceiling. Separately, dividing each displayed weight by 100.01% violates zero-based rows 4, 8, 13 and 15.

**Acceptance:** Keep the exact rational recipe as the reference. Recheck any displayed or discretized recipe before attaching a verdict. Retain both rounding cases and the exact passing control. A recipe rejection is not global infeasibility.

### P4-03 · Admissible scenario versus designated benchmark

C 548–554, W 15–45, R 37–54. Replay lines 44–52.

Changing nominal beef moisture from 0.62 to 0.60 passes with both original certificates. With the original nominal ingredients, different in-range yields and newly solved nominal certificates also pass at zero gap. The checker permits these scenarios by design. It cannot establish the identity of the designated CSV baseline by itself.

| Nominal yield | Nominal USD/kg raw | Premium USD/kg raw |
|---|---:|---:|
| 0.88 | 3.012337 | 0.556680 |
| 0.90 | 3.078750 | 0.490267 |
| 0.92 | 3.145163 | 0.423854 |

**Acceptance:** Distinguish the published comparison from scenario analysis. Check exact ingredient order, nominal compositions and 0.90 yield when asserting benchmark identity. Keep valid alternate scenarios available to the generic checker.

## Model boundaries

### P4-04 · No operating margin on four limits

C 159–168, W 20–24 and 69–72. Replay lines 28–37 and 53–60.

One coupled lot gives raw fat 0.264, branch 2 total 0.4848 and protein 0.1104. At yield 0.88, fat and SPI reach 30% and 2%. At 0.92, combined fat and added water reaches 40% and protein reaches 12%. These are different yield endpoints. The 1% residual example still attains the protein floor. A hypothetical protein loss of 0.0001 per unit raw mass at the same 0.92 yield would give 11.98913% protein. That sensitivity is outside the moisture-only theorem.

**Review:** Preserve the zero-slack controls. Separate modeled guarantees from equipment tolerance, dosing accuracy and retention assumptions. No new loss assumption is approved here.

### P4-05 · Zero-residual meat binds branch 2

C 23–26 and 86–100, W 74–93. Replay lines 28–37 and 53–60.

Beef (22%, 62%, 16%) and pork (53%, 38%, 9%) exhaust mass with fat, moisture and protein alone. Assuming a minimum 1% other material in both meats would reduce this recipe's branch 2 maximum by 0.01 times the combined meat weight, or about 0.79555 finished percentage points at yield 0.92. The resulting 39.20445% is a sensitivity calculation at fixed weights, not a reoptimized price or validated residual floor.

**Review:** Require supplier evidence before adopting a residual constraint. Avoid double-counting salt within ash. Keep the original mass-closure comparison intact.

### P4-06 · Generic coefficients outside the exact family

C 86–106. Replay lines 39–42.

For moisture 0.1, zero protein and fat, and salt in [0,1], the valid box admits at most 0.9 salt. The functional 2s has exact maximum 1.8, while coupledUpper returns 1.9. The bound remains sound. No loss of tightness was found in the current 22 rows. For coefficients in {−4,0,1} the exact maximum is k·lo + min(1 − sum(lo), sum(hi_i − lo_i for k_i = 1)). Allocate available capacity to unit-positive coordinates and leave the others at their lower bounds.

**Review:** Keep generic soundness distinct from family-specific equality. Preserve this example against future generalization.

## Additional assurance

### P4-07 · Case C contradiction independent of upper-bound attainment

C 335–359 and 447–455, W 95–114. Replay lines 15–20.

The alternative Farkas ray has nonzero coordinates only at zero-based rows 1, 6 and 15, with multipliers 0.08, 0.80 and 1. No coupledUpper row participates. At the attainable lower protein corner, all non-SPI ingredients have at most 8% protein and SPI has 88%. Its share is capped at 0.0176. The total is at most 0.08 + 0.80 × 0.0176 = 0.09408, below the required 0.1104. Lean checks the ray, the positive margin 0.01632 and the infeasible verdict.

**Acceptance:** Retain as an independent positive control for the specified widened model. This does not establish infeasibility under different supplier assumptions.

## Handoff

1. **Gemini** replays the baseline and records a disposition, scope and acceptance criteria per ID in DECISIONS.md. Identify which observations need code, a test, documentation or supplier evidence.
2. **Claude** implements accepted changes additively under AGENTS.md. Preserve frozen v1 files and earlier audits. Keep the baseline optimum 2319860921/650000000 and premium 24513357/50000000 USD/kg raw unless a separate benchmark is explicitly approved. Report focused commits, regressions, build, axiom and Python test results.
3. **Gemini** independently checks the resulting commits, including P4-01 verdict precedence and the unchanged physical assumptions. Keep publication and push pending Bryan's approval.
