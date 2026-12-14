# Phase 3 adversarial audit and handoff

14 December 2026 · baseline `aa20710` · Lean 4.36.0 · pending Gemini review

The baseline costs and exact LP certificates reproduced. The main risks are which problem the certificate describes, how the inputs are interpreted, and what the result is claimed to establish. No finding below demonstrates an unsound Lean inference.

## Reproduce before editing

Use the repository root at the handoff commit with the original implementation from `aa20710`. The audit files were added after that baseline. Use the Python environment described in [STATE.md](../../STATE.md).

```powershell
lake build
python -m unittest python/test_solve_and_emit.py
python audits/phase-3/replay.py
```

[replay.py](replay.py) creates temporary copies, compiles the control and four independently changed Lean witnesses via `lake env lean`, and removes the scratch directory. It never regenerates the tracked Witnesses.lean. Success means **the baseline observations reproduced**, including expected exceptions. After remediation, the corresponding observations should stop reproducing. Preserve this historical replay and write separate acceptance tests. Line references below are for aa20710. W means RobustFormulation/Witnesses.lean and P means python/solve_and_emit.py.

## High priority

### P3-01 · Nominal data are unbound to the robust box
RobustLP.lean 216–231, W 22–36, 54–68, P 540–557. After CSV validation, replace only beef nominal fat with 0.17, below the 0.18 minimum. The regenerated witness compiles. The nominal optimum falls to $3.056495/kg and the premium rises to $0.676179/kg. The original CSV validator catches this on ordinary import. The test simulates an emitter fault. A point box around the supplied nominal does not prove membership in the original box.

**Acceptance:** Verify nominal list alignment, original-box membership and the declared yield baseline before accepting the comparison. Reject the altered nominal while retaining the original certificate.

### P3-02 · Case C depends on the uncertainty set
W 86–110, P 528–537 and 566–571, STATE.md 16. At 8% beef protein, even 22% fat and 64% moisture leave at least 6% unmodeled mass. If beef residual mass is capped at 2%, protein must be at least 12%. This is a sensitivity assumption requiring supplier evidence. With that floor alone, 96.8% beef, 1.7% salt and 1.5% seasoning satisfy all 22 LP rows. The original Farkas result remains valid for its original box.

**Acceptance:** Qualify the infeasibility claim by the input set. Retain the original ray and the conditional feasible control. No change to supplier limits is authorized by this example.

### P3-03 · Duplicate headers silently override a supplier bound
P 55–61, 90–101, 180–190. Prepend a second fat_max column with 0.32 for beef. Leave the existing 0.22 column last. DictReader selects 0.22. Control and altered emissions are byte-identical within each environment. Using 0.32 in the same independent-box calculation gives 34.9307% finished fat at 88% yield. This is a conflicting file, not evidence of an actual lot.

**Acceptance:** Reject duplicate headers before constructing row dictionaries. Test both column orders and a valid control.

### P3-04 · Regression identity can change while assertions stay green
SPEC.md 75–76, W 88–131, P 528–537 and 586–590. Two independent compilations pass. First, change D to 20% beef and 56.8% water with all other weights unchanged. Second, change C's beef protein minimum from 8% to 7% while retaining the same ray. The predicates still hold for the substituted scenarios.

**Acceptance:** Bind D to the required recipe and C to the declared changes from the original inputs. Test each mutation independently.

## Medium priority

### P3-05 · Units and attribution of the premium
W 23–57, P 544–557, STATE.md 14 and 28. The exact joint premium is 171720758689/262600000000 USD per kg of raw mix, or 21.23996%. It includes both ingredient and yield uncertainty.

| Scenario | USD/kg raw mix |
|---|---:|
| Nominal inputs, yield 0.90 | 3.078750 |
| Nominal inputs, yield interval | 3.202847 |
| Box inputs, yield 0.90 | 3.624430 |
| Box inputs, yield interval | 3.732675 |
| Meat fat + moisture + protein ≤ 1, yield interval | 3.569017 |

The last row tightens rows 10–13 for the two meat streams. The adjusted extrema are attainable at minimum protein. The premium becomes $0.49026714/kg, about 25% lower. The sensitivity runs use Python rational primal-dual checks only. At a common 90% yield the original ingredient premium would be $0.726584/kg finished, excluding processing costs.

**Acceptance:** Label mass basis, baseline yield and uncertainty set. Keep model sensitivity separate from Lean-certified results.

### P3-06 · Case B has two independent causes
W 62–84, P 479–495. With nominal ingredients alone, 0.27/0.88 = 30.6818% finished fat and 0.018/0.88 = 2.04545% SPI under the model. With adverse fat and 90% yield, finished fat reaches 32.0744%. Replacing beef and pork moisture in advLot with 61% and 37% leaves each meat at 99% combined fat, moisture and protein. Lean still proves failure at 88% yield, with 32.8033% fat.

**Acceptance:** Keep the mass-consistent lot and isolate yield-only and composition-only failures. Mass closure alone does not establish commercial availability.

### P3-07 · Degenerate optimum cannot be reconstructed
P 379–408. A = [[1,1,-1],[1,-1,1]], b = [1,1], c = [1,0,0]. HiGHS succeeds. The positive-support heuristic drops zero-valued basic variables. Reconstruction raises an error even though x = [1,0,0], y = [1/2,1/2] and objective 1 pass the exact checker.

**Acceptance:** Recover an exact optimal pair on this fixture. Keep rejection of invalid certificates. This is a retrieval failure.

### P3-08 · Small exact contradiction missed by ray search
P 411–448. For x ≥ 1 and x ≤ 0.9999999999, y = [1,1] gives zero column product and positive margin 10⁻¹⁰. The exact checker accepts it. The search reports that the LP looks feasible.

**Acceptance:** Test the exact ray and distinguish failure to recover a certificate from established feasibility. Preserve a feasible near-boundary control.

## Additional replay finding · version-dependent output

python/test_solve_and_emit.py 176 and W 31. All 18 tests passed with Anaconda SciPy 1.7.1. SciPy 1.15.3 passed 17 of 18. Only test_emitted_file_matches_committed failed. The nominal dual uses different representatives of duplicate endpoint constraints at point yield. Both generated files compile and the exact objectives agree. Review whether byte stability is required across versions or only in a pinned environment.

## Scope and ownership

- **Gemini:** Replay first. Record accept, defer or reject with supporting evidence for each ID and the version issue. Distinguish spec scope, model sensitivity and implementation defects. Check the baseline phrases “Legally compliant” (SPEC.md 73), “loophole blends” (87), “no blend ... can pass” (STATE.md 16) and “every number” (W 2–3). The checker assumes source data and a moisture-only yield model. [9 CFR 318.22(b)](https://www.law.cornell.edu/cfr/text/9/318.22) specifies laboratory determinations. A seasoning weight does not establish curing-agent or phosphate compliance under [9 CFR 319.180(a)](https://www.law.cornell.edu/cfr/text/9/319.180). See also the [binder table](https://www.law.cornell.edu/cfr/text/9/424.21). Preserve explicit exclusions in SPEC.md 88.
- **Claude:** Implement accepted changes only, with positive and negative controls. Keep P3-02 and P3-05 sensitivity assumptions separate from the frozen benchmark. Follow AGENTS.md, preserve theorems and return focused commits, build and axiom results, Python test results and exact objective comparisons.
- **Gemini closeout:** Independently replay the accepted regressions against the implementation commits. Record any residual assumptions in DECISIONS.md.
