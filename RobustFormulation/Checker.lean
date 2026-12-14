import RobustFormulation.Types
import RobustFormulation.BoxRobust
import RobustFormulation.Certificates

namespace RobustFormulation

/-- Computable Boolean check that an interval satisfies `lo ≤ hi`. -/
def checkIntervalValid (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi)

/-- Soundness of `checkIntervalValid`: passing the Boolean check proves `iv.lo ≤ iv.hi`. -/
theorem checkIntervalValid_sound (iv : Interval) :
    checkIntervalValid iv = true → iv.lo ≤ iv.hi :=
  of_decide_eq_true

end RobustFormulation
