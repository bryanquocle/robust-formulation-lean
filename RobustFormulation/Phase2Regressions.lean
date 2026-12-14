import RobustFormulation.Checker

/-!
# Phase 2 remediation regressions

Positive and negative tests for every item in
`audits/phase-2/Gemini-Dispositions-and-Remediation-Handoff.md`. Fixtures mirror
`audits/phase-2/Phase2Attack.lean` (left unchanged as baseline evidence against `435939c`).
Every check is a kernel-checked `example`, so a regression breaks `lake build`.
-/

namespace RobustFormulation.Phase2Regressions
open RobustFormulation

set_option maxHeartbeats 4000000

def L := defaultFSISLimits
def pt (v : Rat) : Interval := ⟨v, v⟩

def beef : IngredientBox := ⟨"beef_80_20", .skeletalMeat, .group1, ⟨18/100, 22/100⟩, ⟨60/100, 64/100⟩, ⟨16/100, 18/100⟩, pt 0, 62/10⟩
def pork : IngredientBox := ⟨"pork_50_50", .skeletalMeat, .group1, ⟨47/100, 53/100⟩, ⟨36/100, 42/100⟩, ⟨9/100, 11/100⟩, pt 0, 26/10⟩
def spi : IngredientBox := ⟨"soy_protein_isolate", .binderSPI, .group2, ⟨5/1000, 15/1000⟩, ⟨4/100, 6/100⟩, ⟨88/100, 92/100⟩, ⟨5/1000, 15/1000⟩, 48/10⟩
def salt : IngredientBox := ⟨"salt", .salt, .none, pt 0, pt 0, pt 0, ⟨995/1000, 1⟩, 3/10⟩
def spice : IngredientBox := ⟨"seasoning_cure", .seasoning, .group2, ⟨1/100, 3/100⟩, ⟨4/100, 8/100⟩, ⟨6/100, 10/100⟩, ⟨8/100, 12/100⟩, 85/10⟩
def water : IngredientBox := ⟨"water_ice", .waterIce, .none, pt 0, pt 1, pt 0, pt 0, 1/100⟩
def chicken : IngredientBox := ⟨"chicken", .poultryMeat, .group1, pt (4/100), pt (74/100), pt (21/100), pt 0, 1⟩

/-- Valid robust meat blend (positive control used throughout). -/
def good : Blend := [(beef, 55/100), (pork, 15/100), (water, 254/1000), (spi, 15/1000), (salt, 16/1000), (spice, 15/1000)]

/-! ## Baseline sanity -/

example : evaluate L good = .verified := by decide +kernel
example : checkValid L good = true := by decide +kernel

/-! ## RT-01: role / protein-group consistency -/

def swap (i : IngredientBox) : Blend := [(beef, 53/100), (pork, 12/100), (water, 302/1000), (i, 17/1000), (salt, 16/1000), (spice, 15/1000)]
def bad : IngredientBox := {beef with fat := pt (20/100), moisture := pt (655/1000), protein := pt (144/1000)}
def swap2 (i : IngredientBox) : Blend := [(bad, 65/100), (water, 302/1000), (i, 175/10000), (salt, 155/10000), ({spice with protein := pt (1/10)}, 15/1000)]

example : evaluate L (swap {spi with proteinGroup := .group1}) = .invalid := by decide +kernel
example : evaluate L (swap2 {spi with proteinGroup := .group1}) = .invalid := by decide +kernel
example : checkRobust L (swap2 {spi with proteinGroup := .group1}) = false := by decide +kernel
-- positive control: the correctly labeled blend is valid and fails only on branch 2
example : evaluate L (swap2 spi) = .indeterminate := by decide +kernel
example : checkValid L (swap2 spi) = true := by decide +kernel
example : affineUpperB (upperSum branch2K (swap2 spi)) 1
    (L.maxFatPlusAddedWater - 1 + 4 * L.group2Allowance) L.cookYield = false := by decide +kernel
-- other role contradictions
example : roleGroupValid {water with proteinGroup := .group2} = false := by decide +kernel
example : roleGroupValid {salt with protein := pt (1/100)} = false := by decide +kernel
example : roleGroupValid {spice with proteinGroup := .none} = false := by decide +kernel
example : roleGroupValid {spice with proteinGroup := .none, protein := pt 0} = true := by decide +kernel
example : roleGroupValid {chicken with proteinGroup := .group2} = false := by decide +kernel

/-! ## RT-02: duplicate ingredient names -/

def dup (i : IngredientBox) : Blend := [(beef, 75/100), (water, 189/1000), (spi, 15/1000), (i, 15/1000), (salt, 16/1000), (spice, 15/1000)]
def dup2 (i : IngredientBox) : Blend := [(beef, 75/100), (water, 203/1000), (spi, 15/1000), (i, 15/1000), (salt, 17/1000)]

example : evaluate L (dup {spi with role := .waterIce}) = .invalid := by decide +kernel
example : evaluate L (dup2 {spi with role := .seasoning}) = .invalid := by decide +kernel
-- passes RT-01 on its own; only the duplicate-name check rejects it
example : roleGroupValid {spi with role := .seasoning} = true := by decide +kernel
example : evaluate L (dup {spi with costPerKg := 5}) = .invalid := by decide +kernel
-- positive control: consistent split lots aggregate and verify
def splitLots : Blend := [(beef, 30/100), (beef, 25/100), (pork, 15/100), (water, 254/1000), (spi, 15/1000), (salt, 16/1000), (spice, 15/1000)]
example : evaluate L splitLots = .verified := by decide +kernel

/-! ## RT-03: poultry cap, 15% of total ingredients excluding water (9 CFR 319.180(a)) -/

def bird : Blend := [(beef, 65/100), (chicken, 20/100), (water, 118/1000), (salt, 17/1000), (spice, 15/1000)]
example : evaluate L bird = .indeterminate := by decide +kernel
example : checkValid L bird = true := by decide +kernel
-- positive control: 10% poultry under a cap of 0.15 · (1 - 0.204) = 0.1194
def bird10 : Blend := [(beef, 65/100), (chicken, 10/100), (water, 204/1000), (spi, 15/1000), (salt, 16/1000), (spice, 15/1000)]
example : evaluate L bird10 = .verified := by decide +kernel
example : defaultFSISLimits.maxPoultryExclWater = 3/20 := by decide +kernel

/-! ## RT-04: shrink coverage `1 - Y ≤ W_raw` -/

def base (f w p : Rat) : Blend := [({beef with fat := pt f, moisture := pt w, protein := pt p}, 968/1000), (salt, 17/1000), (spice, 15/1000)]
def dry := base (1/100) (5/100) (9/10)
def shrinkOK (b : Blend) : Bool := affineLowerB (lowerSum moistureK b) 1 (-1) L.cookYield

example : evaluate L dry = .indeterminate := by decide +kernel
example : shrinkOK dry = false := by decide +kernel
-- meat line sized so the worst-case W_raw is exactly 0.12, 0.12 - 0.0001, or spans [0.10, 0.14]
def shrinkBlend (m : Interval) : Blend :=
  [({beef with moisture := m}, 968/1000), (salt, 17/1000), (spice, 15/1000)]
example : lowerSum moistureK (shrinkBlend (pt (1194/9680))) = 12/100 := by decide +kernel
example : shrinkOK (shrinkBlend (pt (1194/9680))) = true := by decide +kernel
example : shrinkOK (shrinkBlend (pt (1193/9680))) = false := by decide +kernel
example : evaluate L (shrinkBlend (pt (1193/9680))) = .indeterminate := by decide +kernel
example : lowerSum moistureK (shrinkBlend ⟨994/9680, 1388/9680⟩) = 10/100 := by decide +kernel
example : upperSum moistureK (shrinkBlend ⟨994/9680, 1388/9680⟩) = 14/100 := by decide +kernel
example : shrinkOK (shrinkBlend ⟨994/9680, 1388/9680⟩) = false := by decide +kernel
example : evaluate L (shrinkBlend ⟨994/9680, 1388/9680⟩) = .indeterminate := by decide +kernel
-- the normal blend clears shrink coverage
example : shrinkOK good = true := by decide +kernel

/-! ## RT-05: limit domain and the frozen benchmark -/

def fatty := base (28/100) (49/100) (22/100)
def flat := base (20/100) (62/100) (17/100)
example : evaluate {L with minProtein := -1} flat = .invalid := by decide +kernel
example : evaluate {L with minSalt := 3/100} flat = .invalid := by decide +kernel
example : evaluate {L with maxFat := 11/10} flat = .invalid := by decide +kernel
example : evaluateFrozenFSISBenchmark fatty = .indeterminate := by decide +kernel
example : evaluateFrozenFSISBenchmark good = .verified := by decide +kernel
example : evaluateFrozenFSISBenchmark flat = .verified := by decide +kernel
-- the generic API still accepts in-domain altered limits; only the frozen wrapper is the benchmark
example : checkRobust {L with maxFat := 31/100} fatty = true := by decide +kernel
example : checkFrozenFSISBenchmark fatty = false := by decide +kernel

/-! ## G-01: COA and cost domain -/

example : evaluate L [({beef with fat := ⟨-1/100, 22/100⟩}, 55/100), (pork, 15/100), (water, 254/1000), (spi, 15/1000), (salt, 16/1000), (spice, 15/1000)] = .invalid := by decide +kernel
example : evaluate L [({beef with moisture := ⟨60/100, 11/10⟩}, 55/100), (pork, 15/100), (water, 254/1000), (spi, 15/1000), (salt, 16/1000), (spice, 15/1000)] = .invalid := by decide +kernel
example : evaluate L [(beef, 55/100), (pork, 15/100), (water, 254/1000), ({spi with costPerKg := -1}, 15/1000), (salt, 16/1000), (spice, 15/1000)] = .invalid := by decide +kernel
example : checkLineValid ({spice with fat := ⟨0, 1⟩}, 15/1000) = true := by decide +kernel

/-! ## G-02: full yield guard inside `RobustEndpoints` -/

example {lim : FSISLimits} {b : Blend} (h : RobustEndpoints lim b) :
    0 < lim.cookYield.lo ∧ lim.cookYield.lo ≤ lim.cookYield.hi ∧ lim.cookYield.hi ≤ 1 :=
  ⟨h.yieldPos, h.yieldLeHi, h.yieldHiLeOne⟩
example : evaluate {L with cookYield := ⟨92/100, 88/100⟩} good = .invalid := by decide +kernel
example : evaluate {L with cookYield := ⟨88/100, 11/10⟩} good = .invalid := by decide +kernel
example : evaluate {L with cookYield := ⟨0, 92/100⟩} good = .invalid := by decide +kernel

/-! ## 9 CFR 318.22(b) Group 2 threshold: below, at, above 1% -/

-- Y = 1: W 0.60, P 0.15
example : addedWater318 (6/10) (15/100) (5/1000) 1 (1/100) = 0 := by decide +kernel
example : addedWater318 (6/10) (15/100) (1/100) 1 (1/100) = 0 := by decide +kernel
example : addedWater318 (6/10) (15/100) (2/100) 1 (1/100) = 1/25 := by decide +kernel
-- Y = 0.9: P2_fin = 0.009, 0.010, 0.020
example : addedWater318 (6/10) (15/100) (81/10000) (9/10) (1/100) = -1/9 := by decide +kernel
example : addedWater318 (6/10) (15/100) (9/1000) (9/10) (1/100) = -1/9 := by decide +kernel
example : addedWater318 (6/10) (15/100) (18/1000) (9/10) (1/100) = -16/225 := by decide +kernel
-- blend level: Group 2 protein below 1% (no SPI) and above 1% (1.5% SPI) both verify
def noSPI : Blend := [(beef, 75/100), (water, 219/1000), (salt, 16/1000), (spice, 15/1000)]
example : upperSum group2ProteinK noSPI < (1/100) * L.cookYield.lo := by decide +kernel
example : evaluate L noSPI = .verified := by decide +kernel
example : (1/100) * L.cookYield.hi < lowerSum group2ProteinK good := by decide +kernel

/-! ## RT-06: `ε ≥ 0` -/

def A1 := Mat.ofLists [[1, 1]]
def b1 := Vec.ofList [1]
def c1 := Vec.ofList [1, 2]
example : checkPrimalDual 1 2 A1 b1 c1 ⟨[0, 1], [1], 2, 1, 1⟩ = true := by decide +kernel
example : checkPrimalDual 1 2 A1 b1 c1 ⟨[0, 1], [1], 2, 1, 0⟩ = false := by decide +kernel
example : checkPrimalDual 1 2 A1 b1 c1 ⟨[0, 1], [1], 2, 1, -1⟩ = false := by decide +kernel
example : checkPrimalDual 1 2 A1 b1 c1 ⟨[1, 0], [1], 1, 1, 0⟩ = true := by decide +kernel

/-! ## RT-07 / G-03: vector lengths and inequality-form Farkas -/

example : checkPrimalDual 1 2 A1 b1 c1 ⟨[0, 1, 0], [1], 2, 1, 1⟩ = false := by decide +kernel
example : checkPrimalDual 1 2 A1 b1 c1 ⟨[0, 1], [1, 0], 2, 1, 1⟩ = false := by decide +kernel
example : checkFarkas 1 0 (fun _ _ => 0) (Vec.ofList [1]) ⟨[-1]⟩ = true := by decide +kernel
example : checkFarkas 1 0 (fun _ _ => 0) (Vec.ofList [1]) ⟨[-1, 0]⟩ = false := by decide +kernel
-- `-x ≥ 1, x ≥ 0` is infeasible; ray `y = 1` certifies it
def A2 := Mat.ofLists [[-1]]
example : checkFarkasIneq 1 1 A2 b1 ⟨[1]⟩ = true := by decide +kernel
example : checkFarkasIneq 1 1 A2 b1 ⟨[-1]⟩ = false := by decide +kernel
example : checkFarkasIneq 1 1 A2 b1 ⟨[1, 0]⟩ = false := by decide +kernel
example : ¬ ∃ x : Vec, (∀ j < 1, 0 ≤ x j) ∧ (∀ i < 1, b1 i ≤ mulVec A2 1 x i) :=
  checkFarkasIneq_sound (cert := ⟨[1]⟩) (by decide +kernel)
-- a feasible system (`x ≥ 1`) admits no valid ray of this shape
example : checkFarkasIneq 1 1 (Mat.ofLists [[1]]) b1 ⟨[1]⟩ = false := by decide +kernel

/-! ## Case D stays rejected by all three independent constraints -/

def caseD : Blend := [(water, 768/1000), (spi, 20/100), (salt, 17/1000), (spice, 15/1000)]
example : evaluate L caseD = .indeterminate := by decide +kernel
example : decide (L.minSkeletalMeat ≤ roleSum .skeletalMeat caseD) = false := by decide +kernel
example : affineUpperB (roleSum .binderSPI caseD) 0 L.maxFinishedSPI L.cookYield = false := by decide +kernel
example : affineUpperB (upperSum branch2K caseD) 1
    (L.maxFatPlusAddedWater - 1 + 4 * L.group2Allowance) L.cookYield = false := by decide +kernel

end RobustFormulation.Phase2Regressions
