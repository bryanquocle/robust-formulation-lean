import RobustFormulation.Types

namespace RobustFormulation

/-- Rational primal-dual pair supplied by an external LP solver (HiGHS/SciPy)
    to certify ε-optimality via Weak Duality (`c^T x - b^T y ≤ eps`). -/
structure PrimalDualCert where
  primal : List Rat
  dual : List Rat
  primalObj : Rat
  dualObj : Rat
  epsilon : Rat
  deriving Repr

/-- Rational Farkas ray `y` certifying robust infeasibility (`y^T M ≥ 0 ∧ y^T b < 0`). -/
structure FarkasCert where
  ray : List Rat
  deriving Repr

end RobustFormulation
