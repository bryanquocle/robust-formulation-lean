import RobustFormulation.Types

namespace RobustFormulation

/-- Membership of a concrete composition value `x` inside COA interval `iv`. -/
def inInterval (x : Rat) (iv : Interval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Worst-case upper endpoint for a signed coefficient `coeff * v` when `weight ≥ 0`.
    Phase 2 will prove that any realization in `iv` is bounded above by this value. -/
def worstCaseUpperCoeff (coeff : Rat) (iv : Interval) : Rat :=
  if coeff ≥ 0 then coeff * iv.hi else coeff * iv.lo

/-- Worst-case lower endpoint for a signed coefficient `coeff * v` when `weight ≥ 0`.
    Phase 2 will prove that any realization in `iv` is bounded below by this value. -/
def worstCaseLowerCoeff (coeff : Rat) (iv : Interval) : Rat :=
  if coeff ≥ 0 then coeff * iv.lo else coeff * iv.hi

end RobustFormulation
