# Specification: Robust Food Formulation Under Ingredient Variability

- **Target Benchmark:** USDA FSIS Cooked Sausage (`9 CFR 319.180`) under supplier COA box uncertainty $A \in [\underline{A}, \overline{A}]$.
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4 only; no Mathlib).

---

## 1. Decision Variables & Statutory Constraints

For ingredient blend vector $x \in \mathbb{Q}^n$:
- Non-negativity & unit batch mass: $x_j \ge 0$, $\sum_{j=1}^n x_j = 1$.
- Each ingredient $j$ has COA uncertainty intervals for fat $f_j \in [\underline{f}_j, \overline{f}_j]$, moisture $w_j \in [\underline{w}_j, \overline{w}_j]$, protein $p_j \in [\underline{p}_j, \overline{p}_j]$, and salt $s_j \in [\underline{s}_j, \overline{s}_j]$.
- **Regulatory & Process Constraints (`9 CFR 319.180`):**
  1. **Fat ceiling:** $\sum_j f_j x_j \le 0.30$
  2. **Fat + added water ceiling:** With $W_{\text{added}} = W_{\text{total}} - 4 P_{\text{total}}$, linearized as:
     $$\sum_j (f_j + w_j - 4 p_j) x_j \le 0.40$$
  3. **Protein floor:** $\sum_j p_j x_j \ge 0.12$
  4. **Salt band:** $0.018 \le \sum_j s_j x_j \le 0.022$
  5. **Seasoning/cure target:** $x_{\text{seasoning\_cure}} = 0.015$

---

## 2. Core Theorems to Prove (Phase 2)

1. **`BoxRobust`:** $\forall x \ge 0,\; \forall A \in [\underline{A}, \overline{A}]$, worst-case endpoint compliance implies compliance for every realization in the box (including signed linear combinations such as $f_j + w_j - 4 p_j$, where the upper endpoint uses $\overline{f}_j + \overline{w}_j - 4 \underline{p}_j$).
2. **`WeakDuality`:** For primal-feasible $x \ge 0$ ($A x \ge b$) and dual-feasible $y \ge 0$ ($A^T y \le c$), $b^T y \le c^T x$, certifying $\epsilon$-optimality when $c^T x - b^T y \le \epsilon$.
3. **`Farkas`:** $y^T M \ge 0 \land y^T b < 0 \implies \neg \exists x \ge 0,\; M x = b$, providing an independently checkable certificate of robust infeasibility.
4. **`Checker` Soundness:** A computable `Bool` verifier proved sound (`checkRobust ... = true → ∀ A ∈ Box, Compliant A x`).

---

## 3. Four-Valued Verdict Contract

Every evaluation returns one of `verified | infeasible | indeterminate | invalid`:
- **`verified`**: All admissible realizations in the uncertainty box satisfy every constraint.
- **`infeasible`**: Verified Farkas certificate proves no non-negative blend satisfies the robust constraints.
- **`indeterminate`**: Interval uncertainty overlaps a regulatory boundary or optimality gap exceeds $\epsilon$ (never equated with physical failure).
- **`invalid`**: Input intervals ($\text{lo} > \text{hi}$), weights, or assumptions fail validity checks.

---

## 4. Trusted Computing Base (TCB)

| Layer | Axiomatized / Assumed | Mechanically Proved in Lean 4 |
| --- | --- | --- |
| Regulatory spec | `9 CFR 319.180` numerical cutoffs & $W_{\text{added}} = W_{\text{total}} - 4P_{\text{total}}$ rule | Universal satisfaction across all $A \in [\underline{A}, \overline{A}]$ |
| Physical inputs | Supplier COA intervals $[\underline{A}_{ij}, \overline{A}_{ij}]$ & batch homogeneity | Interval soundness, weak duality, Farkas infeasibility |
| Solver | External LP solver (SciPy/HiGHS) produces candidate $(x^*, y^*)$ | Checker rejects any floating-point drift or invalid certificate |

---

## 5. 4-Phase Roadmap

- **Phase 1 (Complete):** Repo skeleton, frozen `SPEC.md`, COA CSV, compiling starter Lean 4 types/checker.
- **Phase 2 (Next — Claude):** Prove `BoxRobust`, `WeakDuality`, `Farkas`, and `checkRobust_sound` with zero `sorry`s.
- **Phase 3 (Claude + Gemini audit):** Python HiGHS solver $\to$ `Witnesses.lean` generator covering Passing Robust Witness (Price of Robustness), Nominal-Passes/Robust-Fails Counterexample, and Farkas Robustly Infeasible Witness.
- **Phase 4 (Optional V2):** Coupled physical simplex uncertainty $f_j + w_j + p_j + \text{ash}_j = 1$ to tighten conservative box bounds.
