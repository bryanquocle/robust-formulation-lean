import RobustFormulation.Witnesses
import RobustFormulation.Phase4Witnesses
import RobustFormulation.Phase4Regressions
import RobustFormulation.Phase5Regressions
import RobustFormulation.Phase6Regressions
import RobustFormulation.Phase7Regressions
import RobustFormulation.Phase8Regressions
import RobustFormulation.Phase8_1Regressions
import RobustFormulation.AllergenGraph
import RobustFormulation.Phase9Witnesses
import RobustFormulation.Phase9Regressions
import Lean

/-!
WR-10 environment audit (run: `lake env lean scripts/axiom_audit.lean`).

Walks every compiled constant under `RobustFormulation.*` and fails unless
1. no `axiom` is declared under `RobustFormulation.*`, and
2. every theorem there (explicit, compiler-generated and `Prop` structure fields alike) depends
   only on `propext`, `Classical.choice` and `Quot.sound`.
It then prints each explicit, source-located public theorem as `EXPLICIT <name>`;
`scripts/ci_audit.py` checks that set against the `#print axioms` targets of
`RobustFormulation/AxiomAudit.lean` (no omissions, duplicates or stale names).
-/

open Lean Elab Command

namespace RobustFormulationAudit

/-- Name suffixes Lean generates for equations, injectivity, `sizeOf` and recursors. -/
def generatedSuffix (s : String) : Bool :=
  s.startsWith "eq_" || s.startsWith "match_" || s.startsWith "proof_" ||
  s ∈ ["eq_def", "inj", "injEq", "sizeOf_spec", "brecOn", "below", "ofNat_ctorIdx", "ctorIdx",
       "noConfusion", "noConfusionType", "recOn", "casesOn", "rec", "binductionOn", "ibelow"]

def isExplicitTheorem (env : Environment) (n : Name) : CommandElabM Bool := do
  if isPrivateName n || n.isInternalDetail || env.isProjectionFn n then return false
  match n with
  | .str _ s => if generatedSuffix s then return false
  | _ => return false
  return (← findDeclarationRanges? n).isSome

elab "#robust_formulation_axiom_audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array String := #[]
  let mut thms := 0
  let mut explicit : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless (`RobustFormulation).isPrefixOf n do continue
    match ci with
    | .axiomInfo _ => bad := bad.push s!"AXIOM {n}"
    | .thmInfo _ =>
      thms := thms + 1
      for a in (← collectAxioms n) do
        unless allowed.contains a do bad := bad.push s!"NONSTANDARD {n} uses {a}"
      if ← isExplicitTheorem env n then explicit := explicit.push n
    | _ => pure ()
  let sorted := explicit.qsort (fun a b => a.toString < b.toString)
  let mut out := s!"THEOREMS {thms}\nEXPLICIT_COUNT {sorted.size}\nBAD {bad.size}\n"
  for b in bad do out := out ++ s!"{b}\n"
  for n in sorted do out := out ++ s!"EXPLICIT {n}\n"
  IO.println out
  unless bad.isEmpty do throwError "axiom audit failed: {bad.size} problem(s)"

end RobustFormulationAudit

#robust_formulation_axiom_audit
