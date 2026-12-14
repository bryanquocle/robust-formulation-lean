namespace RobustFormulation

/-- Four-valued verification verdict per SPEC.md §3. -/
inductive Verdict where
  | verified
  | infeasible
  | indeterminate
  | invalid
  deriving Repr, DecidableEq, BEq

/-- Closed rational interval `[lo, hi]` representing a COA specification range. -/
structure Interval where
  lo : Rat
  hi : Rat
  deriving Repr, DecidableEq

/-- Decidable check that an interval is well-formed (`lo ≤ hi`). -/
def Interval.isValid (iv : Interval) : Bool :=
  decide (iv.lo ≤ iv.hi)

/-- Box-uncertain compositional profile for one ingredient. -/
structure IngredientBox where
  name : String
  fat : Interval
  moisture : Interval
  protein : Interval
  salt : Interval
  costPerKg : Rat
  deriving Repr

/-- Statutory and formulation constraints derived from 9 CFR 319.180. -/
structure FSISLimits where
  maxFat : Rat
  maxFatPlusAddedWater : Rat
  minProtein : Rat
  minSalt : Rat
  maxSalt : Rat
  seasoningTarget : Rat
  deriving Repr

/-- Default cooked-sausage limits under 9 CFR 319.180. -/
def defaultFSISLimits : FSISLimits :=
  { maxFat := 3 / 10
    maxFatPlusAddedWater := 2 / 5
    minProtein := 3 / 25
    minSalt := 9 / 500
    maxSalt := 11 / 500
    seasoningTarget := 3 / 200 }

end RobustFormulation
