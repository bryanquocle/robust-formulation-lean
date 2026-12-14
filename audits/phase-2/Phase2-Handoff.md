# Phase 2 audit handoff for robust-formulation-lean

Baseline main at 435939c · Lean 4.36.0 · 14 December 2026

## First action — preserve the working tree

RT-00. The live RobustFormulation/BoxRobust.lean starts with # Context Bundle at line 1. HEAD starts with import RobustFormulation.Types. Preserve the entire modified file outside the repository and review the diff before recovery. Do not discard uncommitted work. Reproduce against a clean copy of 435939c. Keep source recovery separate from remediation.

## Gemini — review before implementation

Read AGENTS.md, SPEC.md, STATE.md and the latest DECISIONS.md entries. Review the following proposals against SPEC sections 1–5. Return one disposition per ID, the affected contract clause, and the expected verdict or test. Distinguish trusted supplier information from what Lean can establish. Record accepted decisions in DECISIONS.md. Obtain Bryan's approval for any weakening of frozen requirements.

| ID and source lines at 435939c | Reproduction | Decision and proposed acceptance test |
|---|---|---|
| RT-01 · Checker 38–42, BoxRobust 189–201 | swap spi fails. Changing only SPI to group1 passes. swap2 repeats this with a realizable lot. | Reject contradictory binderSPI/group1 metadata as invalid. Recheck both protein branches with valid labels. |
| RT-02 · Checker 38–46, 83–85 | dup2 counts the same SPI as 1.5% binder plus 1.5% seasoning. | Reject conflicting identities. Preserve valid split rows with consistent metadata and aggregate their weights. Specify which identity source is trusted. |
| RT-03 · Types 19–25, Checker 83–85 | bird passes with 20% chicken and 11.8% added water. | Decide whether poultry is excluded from this pilot via a trusted ingredient list or modeled explicitly. A free-text name cannot establish species. The witness must not get a product-level pass. |
| RT-04 · BoxRobust 228–246, Checker 80–92 | dry passes although maximum raw water is 0.0496 and minimum shrink is 0.08. | Require raw water to cover shrink throughout the box. Test equality, just below, and a box spanning the boundary. Decide invalid versus indeterminate for partial physical feasibility. |
| RT-05 · Types 51–75, Checker 80–92 | fatty passes with maxFat 0.31. swap passes with group2Allowance 0.02. flat passes with minProtein −1. | Distinguish a named frozen benchmark from generic caller-supplied limits. Altered parameters cannot certify the frozen benchmark. |
| RT-06 · Certificates 102–108, Checker 133–149 | Costs [1,2], x=[0,1], y=[1], A=[[1,1]], b=[1]. Gap 1 passes at epsilon 1. | Valid approximate certificate. Require zero gap for exact price reporting for both solves. |
| RT-07 · Checker 123–142, 161–163 | Zero rows and six columns certify zero mass. One row and no columns admits a Farkas ray. | Valid abstract LP results. Bind certificates to the intended problem, including ingredient order, prices, mass constraint and all required rows. Also test a same-size problem with one altered coefficient. |
| RT-08 · python/solve_and_emit.py 40–47 | Independently replace beef fat_min/nom/max with 0.20000000000000001 / 0.20 / 0.20, or cost_per_kg with NaN. Both passed validation. | Reject both before optimization. Preserve exact decimal ordering and reject nonfinite costs. |

Regulatory references for independent review include [318.22](https://www.law.cornell.edu/cfr/text/9/318.22), [319.180](https://www.law.cornell.edu/cfr/text/9/319.180) and [424.21](https://www.law.cornell.edu/cfr/text/9/424.21). The scope is the stated model. No product release decision follows from these proofs.

## Claude — implement after dispositions

1. Follow repository instructions. On the clean baseline run lake build, then lake env lean with the path to the enclosed Phase2Attack.lean. It asserts the old behavior. Keep it unchanged as baseline evidence.
2. Turn each approved finding into a regression testing the required outcome. Separate metadata and physical validity from LP certificate integration. Keep generic theorems general. RT-06 and RT-07 belong at the application boundary. Do not invert all baseline tests blindly.
3. Include a positive control for each rejection. Check both sides of the 1% protein-group threshold and equality. Ensure a failed recipe never implies global infeasibility without a certificate for the same problem.
4. Run lake build, audit exported theorem axioms, run Lean regressions and CSV tests. Record exact commands, before/after results and residual assumptions. Update STATE.md under 60 lines and make focused commits per AGENTS.md. Return commit IDs to Gemini for independent review.

## Gemini — closeout

Replay the accepted tests on Claude's commits. Check that no proof was weakened, bypassed or made vacuous and that at least one valid benchmark still passes. Mark each finding fixed, deferred or out of scope with evidence.
