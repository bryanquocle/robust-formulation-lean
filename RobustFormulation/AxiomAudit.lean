import RobustFormulation.RobustLP

-- Audit exported theorems: zero `sorry`s (`sorryAx` must never appear) and only the
-- standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
#print axioms RobustFormulation.checkIntervalValid_sound
#print axioms RobustFormulation.boxRobust
#print axioms RobustFormulation.weakDuality
#print axioms RobustFormulation.epsOptimal
#print axioms RobustFormulation.farkas
#print axioms RobustFormulation.checkYieldGuard_sound
#print axioms RobustFormulation.checkRobust_sound
#print axioms RobustFormulation.checkPrimalDual_sound
#print axioms RobustFormulation.checkFarkas_sound
#print axioms RobustFormulation.evaluate_verified_sound
#print axioms RobustFormulation.evaluate_invalid_iff
#print axioms RobustFormulation.defaultFSISLimits_yieldGuard
-- Phase 2 remediation (RT-03..RT-07, G-02)
#print axioms RobustFormulation.farkasIneq
#print axioms RobustFormulation.checkFarkasIneq_sound
#print axioms RobustFormulation.checkFrozenFSISBenchmark_sound
#print axioms RobustFormulation.evaluateFrozenFSISBenchmark_verified_sound
#print axioms RobustFormulation.defaultFSISLimits_limitsValid
-- Phase 3: canonical robust LP bridge and infeasible verdict
#print axioms RobustFormulation.robustLP_feasible_endpoints
#print axioms RobustFormulation.robustLP_of_endpoints
#print axioms RobustFormulation.robustLP_farkas_sound
#print axioms RobustFormulation.checkRobustOptimal_sound
#print axioms RobustFormulation.checkRealizes_sound
#print axioms RobustFormulation.evaluate_infeasible_sound
#print axioms RobustFormulation.evaluateWithFarkas_verified_sound
