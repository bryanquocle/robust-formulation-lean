namespace RobustFormulation

/-- Four-valued verification verdict per SPEC.md §4. -/
inductive Verdict where
  | verified
  | infeasible
  | indeterminate
  | invalid
  deriving Repr, DecidableEq, BEq

/-- Protein classification under 9 CFR 318.22 for added-water calculations. -/
inductive ProteinGroup where
  | group1
  | group2
  | none
  deriving Repr, DecidableEq, BEq

/-- Functional identity role for regulatory caps and meat-content floors. -/
inductive IngredientRole where
  | skeletalMeat
  | poultryMeat
  | waterIce
  | binderSPI
  | salt
  | seasoning
  deriving Repr, DecidableEq, BEq

/-- Closed rational interval `[lo, hi]` representing a COA or yield specification range. -/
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
  role : IngredientRole
  proteinGroup : ProteinGroup
  fat : Interval
  moisture : Interval
  protein : Interval
  salt : Interval
  costPerKg : Rat
  deriving Repr, DecidableEq

/-- Constraints: regulatory (9 CFR 319.180(a) fat and fat + added water, 318.22(b) added water,
    424.21(c) SPI) plus house product specs (protein, salt, seasoning, skeletal-meat floor). -/
structure FSISLimits where
  cookYield : Interval
  maxFat : Rat
  maxFatPlusAddedWater : Rat
  minProtein : Rat
  minSalt : Rat
  maxSalt : Rat
  seasoningTarget : Rat
  maxFinishedSPI : Rat
  group2Allowance : Rat
  minSkeletalMeat : Rat
  maxPoultryExclWater : Rat
  deriving Repr

/-- Default cooked-sausage limits. Regulatory vs house-spec source noted per field. -/
def defaultFSISLimits : FSISLimits :=
  { cookYield := { lo := 22 / 25, hi := 23 / 25 }  -- [0.88, 0.92]
    maxFat := 3 / 10                               -- 30% (9 CFR 319.180(a))
    maxFatPlusAddedWater := 2 / 5                  -- 40% (9 CFR 319.180(a))
    minProtein := 3 / 25                           -- 12% (house spec)
    minSalt := 9 / 500                             -- 1.8% (house spec)
    maxSalt := 11 / 500                            -- 2.2% (house spec)
    seasoningTarget := 3 / 200                     -- 1.5% (house spec)
    maxFinishedSPI := 1 / 50                       -- 2.0% (9 CFR 424.21(c))
    group2Allowance := 1 / 100                     -- 1.0% (9 CFR 318.22(b))
    minSkeletalMeat := 13 / 20                     -- 65% raw skeletal meat floor (house spec; 319.180(a) sets no %)
    maxPoultryExclWater := 3 / 20 }                -- 15% of total ingredients excluding water (9 CFR 319.180(a))

end RobustFormulation
