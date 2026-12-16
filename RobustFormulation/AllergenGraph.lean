/-
Phase 9 (SPEC.md §13, Option 9B): `AllergenGraph`, a second, discrete verification engine.

This module has zero imports: it depends only on core Lean `Init` and on nothing in
`RobustFormulation` (no LP kernel, no rationals, no earlier phase).

What is modeled:
* The two-level U.S. major food allergen taxonomy of 21 U.S.C. § 343(w) (FALCPA, plus sesame
  under the FASTER Act 2021, effective Jan 1, 2023): 9 categories, with specific sources for
  fish, crustacean shellfish and the 12 tree nuts FDA's Final Guidance (Edition 5, Jan 2025)
  recognizes. Coconut is not a major tree nut under Edition 5; coconut ingredients are declared
  by common or usual name in the 21 CFR § 101.4 ingredient list (`nonMajorIngredients`).
* Fail-closed epistemic profiles (`.unknown` lots are `.invalid`), a rework genealogy DAG with
  strict topological ranks, and its transitive closure.
* Separation of 21 CFR § 117.135(c)(2)(i) cross-contact control, (c)(2)(ii) labeling and (c)(3)
  sanitation: residue that is not yet mitigated, versus allergens washed to below the swab limit
  of detection (`belowLODHistory`, never "zero"). Precautionary labeling (`palDeclared`) never
  satisfies cross-contact control.
* A Dilworth-style antichain lower bound on changeover washes for any single-line schedule.

Six legal and epistemic levels, kept separate (Gate 3):
1. 21 U.S.C. § 343(w): major allergens used as direct ingredients, including those carried in
   by rework, are declared (rule (ii), `effectiveDirect ⊆ declaredLabel`).
2. 21 U.S.C. § 343(a): labels are truthful; a free-from claim never contradicts the label, the
   "may contain" statement or any present or possible allergen, and "may contain" never names
   an actual ingredient (`LabelConsistent`, rule (iii)).
3. 21 CFR § 117.135(c)(2)(i)/(ii) and (c)(3): preventive allergen cross-contact, labeling and
   sanitation controls (`checkCrossContactSafe`, `stepCleaning`, `validatedWetWash`).
4. 21 CFR § 101.4(a): ordinary ingredient naming for non-major allergenic ingredients such as
   coconut (`nonMajorIngredients`, opaque strings in Lean).
5. FDA Final Guidance, Edition 5 (Jan 2025), non-binding: the 12 recognized tree nuts, coconut
   excluded, and precautionary labeling as voluntary and no substitute for controls.
6. Conservative internal plant policy, stricter than the law: `Line_B` is major-allergen-free
   (`checkLineBAllergenFree`; modeled schedule dedication, not validated physical
   segregation), a dedicated line has no below-LOD history (`checkStrictDedicatedFree`),
   free-from claims have zero tolerance for below-LOD history, and unresolved possible exposure
   carries a "may contain" statement (`unresolvedPossibleExposure ⊆ palDeclared`).

Precautionary labeling is kept apart in three senses: voluntary FDA PAL (Edition 5,
D.11–D.15; truthful, never a substitute for § 343(w) declaration or preventive controls); the
conservative internal labeling policy above; and independent hazard assessment and 21 CFR
§ 117.135 preventive controls, which are not modeled. A "may contain" statement alone is never
proof of adequate physical risk control. Actual allergen transfer, physical facility
segregation, adulteration and statutory misbranding determinations lie outside the model.

Trusted, not proved (outside the kernel): the analytical swab LOD and swab-site selection;
supplier allergen COA and master BOM fidelity, including protein derivatives (caseinate, whey,
tahini), FDA Seafood List species names, and the 21 U.S.C. § 321(qq)(2)(A)–(B) highly refined
oil and petition/notification exemptions; shop-floor adherence to validated sanitation SOPs; a
physically clean line at the start of each evaluated shift (`emptyLineState`) unless shifts are
chained with `finalLineState` / `evaluateScheduleFrom`; batch dilution and below-LOD
concentration across rework generations; clinical eliciting doses (ED01 / ED05); and non-U.S.
allergen lists (EU-14, sulfites, gluten). Benchmark data in `data/allergen_skus.csv` are
synthetic specifications.

Implementation note: the inductive types derive `DecidableEq` only. A separately derived `BEq`
is not `LawfulBEq`, which blocks the core `Decidable (a ∈ l)` instance; `==` is still available
through `instBEqOfDecidableEq`.
-/

namespace RobustFormulation.AllergenGraph

/-! ## Verdicts and the two-level taxonomy -/

/-- Four-valued verdict. -/
inductive AllergenVerdict
  | verified | infeasible | indeterminate | invalid
  deriving Repr, DecidableEq

/-- The 9 U.S. major food allergen categories (21 U.S.C. § 343(w)(1), with sesame added by the
    FASTER Act 2021). -/
inductive AllergenCategory
  | milk | egg | fish | crustaceanShellfish | treeNut | peanut | wheat | soybean | sesame
  deriving Repr, DecidableEq

/-- The 12 tree nuts recognized as major food allergens in FDA's Final Guidance, Edition 5
    (Jan 2025). Coconut is deliberately absent. -/
inductive TreeNutSpecies
  | almond | blackWalnut | brazilNut | californiaWalnut | cashew | hazelnut | heartnut
  | macadamia | pecan | pineNut | pistachio | walnut
  deriving Repr, DecidableEq

/-- Fish species used by the benchmarks (the statute requires the specific species to be
    declared; the list is extensible). -/
inductive FishSpecies
  | salmon | cod | pollock | tuna | tilapia
  deriving Repr, DecidableEq

/-- Crustacean shellfish species used by the benchmarks. -/
inductive ShellfishSpecies
  | shrimp | crab | lobster | crawfish
  deriving Repr, DecidableEq

/-- A specific major food allergen source. -/
inductive Allergen
  | milk | egg
  | fish (s : FishSpecies)
  | crustaceanShellfish (s : ShellfishSpecies)
  | treeNut (s : TreeNutSpecies)
  | peanut | wheat | soybean | sesame
  deriving Repr, DecidableEq

/-- The category of a specific source. -/
def Allergen.category : Allergen → AllergenCategory
  | .milk => .milk
  | .egg => .egg
  | .fish _ => .fish
  | .crustaceanShellfish _ => .crustaceanShellfish
  | .treeNut _ => .treeNut
  | .peanut => .peanut
  | .wheat => .wheat
  | .soybean => .soybean
  | .sesame => .sesame

/-- All 12 recognized tree nuts. -/
def allTreeNuts : List TreeNutSpecies :=
  [.almond, .blackWalnut, .brazilNut, .californiaWalnut, .cashew, .hazelnut, .heartnut,
   .macadamia, .pecan, .pineNut, .pistachio, .walnut]

theorem allTreeNuts_length : allTreeNuts.length = 12 := by decide

theorem allTreeNuts_complete (s : TreeNutSpecies) : s ∈ allTreeNuts := by
  cases s <;> decide

theorem treeNut_species_distinct :
    ∀ a b : TreeNutSpecies, a ≠ b → Allergen.treeNut a ≠ Allergen.treeNut b :=
  fun _ _ h heq => h (Allergen.treeNut.inj heq)

theorem fish_species_distinct :
    ∀ a b : FishSpecies, a ≠ b → Allergen.fish a ≠ Allergen.fish b :=
  fun _ _ h heq => h (Allergen.fish.inj heq)

theorem shellfish_species_distinct :
    ∀ a b : ShellfishSpecies, a ≠ b →
      Allergen.crustaceanShellfish a ≠ Allergen.crustaceanShellfish b :=
  fun _ _ h heq => h (Allergen.crustaceanShellfish.inj heq)

/-- A category-level claim ("tree nut free") covers every specific source in that category. -/
def categoryMembers : AllergenCategory → List Allergen
  | .milk => [.milk]
  | .egg => [.egg]
  | .fish => [.fish .salmon, .fish .cod, .fish .pollock, .fish .tuna, .fish .tilapia]
  | .crustaceanShellfish =>
      [.crustaceanShellfish .shrimp, .crustaceanShellfish .crab,
       .crustaceanShellfish .lobster, .crustaceanShellfish .crawfish]
  | .treeNut => allTreeNuts.map Allergen.treeNut
  | .peanut => [.peanut]
  | .wheat => [.wheat]
  | .soybean => [.soybean]
  | .sesame => [.sesame]

theorem mem_categoryMembers (a : Allergen) : a ∈ categoryMembers a.category := by
  cases a with
  | fish s => cases s <;> decide
  | crustaceanShellfish s => cases s <;> decide
  | treeNut s => cases s <;> decide
  | _ => decide

/-! ## Decidable finite-set algebra on `List Allergen` -/

/-- `xs ⊆ ys` as sets. -/
def SubSet (xs ys : List Allergen) : Prop := ∀ a ∈ xs, a ∈ ys

def checkSubSet (xs ys : List Allergen) : Bool := xs.all (fun a => decide (a ∈ ys))

theorem checkSubSet_iff (xs ys : List Allergen) : checkSubSet xs ys = true ↔ SubSet xs ys := by
  simp [checkSubSet, SubSet]

theorem checkSubSet_sound {xs ys : List Allergen} (h : checkSubSet xs ys = true) :
    SubSet xs ys := (checkSubSet_iff xs ys).1 h

theorem setSubset_refl (xs : List Allergen) : SubSet xs xs := fun _ h => h

theorem setSubset_trans {xs ys zs : List Allergen} (h1 : SubSet xs ys) (h2 : SubSet ys zs) :
    SubSet xs zs := fun a h => h2 a (h1 a h)

/-- Set union (list append; duplicates are harmless for membership). -/
def setUnion (xs ys : List Allergen) : List Allergen := xs ++ ys

theorem mem_setUnion_iff {a : Allergen} {xs ys : List Allergen} :
    a ∈ setUnion xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  simp [setUnion]

/-- Set difference. -/
def setDiff (xs cleared : List Allergen) : List Allergen :=
  xs.filter (fun a => !decide (a ∈ cleared))

theorem mem_setDiff_iff {a : Allergen} {xs cleared : List Allergen} :
    a ∈ setDiff xs cleared ↔ a ∈ xs ∧ a ∉ cleared := by
  simp [setDiff]

def DisjointSet (xs ys : List Allergen) : Prop := ∀ a ∈ xs, a ∉ ys

def checkDisjoint (xs ys : List Allergen) : Bool := xs.all (fun a => !decide (a ∈ ys))

theorem checkDisjoint_iff (xs ys : List Allergen) :
    checkDisjoint xs ys = true ↔ DisjointSet xs ys := by
  simp [checkDisjoint, DisjointSet]

theorem checkDisjoint_sound {xs ys : List Allergen} (h : checkDisjoint xs ys = true) :
    DisjointSet xs ys := (checkDisjoint_iff xs ys).1 h

/-- Set equality (mutual inclusion). -/
def SetEq (xs ys : List Allergen) : Prop := SubSet xs ys ∧ SubSet ys xs

def checkSetEq (xs ys : List Allergen) : Bool := checkSubSet xs ys && checkSubSet ys xs

theorem checkSetEq_iff (xs ys : List Allergen) : checkSetEq xs ys = true ↔ SetEq xs ys := by
  simp only [checkSetEq, Bool.and_eq_true, checkSubSet_iff, SetEq]

/-! ## Epistemic profiles, equipment line state and cleaning -/

/-- A lot's allergen profile: declared direct allergens and supplier-declared cross-contact, or
    `.unknown` (no documentation), which always fails closed. -/
inductive AllergenProfile
  | declared (direct : List Allergen) (supplierCC : List Allergen)
  | unknown
  deriving Repr, DecidableEq

structure AllergenSKU where
  id : String
  name : String
  profile : AllergenProfile
  /-- Ingredients that are not major allergens, declared by common or usual name under
      21 CFR § 101.4 (for example coconut, under FDA Edition 5). -/
  nonMajorIngredients : List String
  freeFromClaims : List Allergen
  deriving Repr, DecidableEq

/-- Changeover actions. Only a validated wet wash with a passing swab (`< LOD`) is effective. -/
inductive CleaningAction
  | none
  | dryBrush
  | validatedWetWash (cleared : List Allergen) (swabBelowLOD : Bool)
  | dedicatedLine
  deriving Repr, DecidableEq

def isEffectiveWash : CleaningAction → Bool
  | .validatedWetWash _ true => true
  | _ => false

/-- Equipment line state:
    * `unmitigatedResidue`: effective direct allergens of earlier runs not yet washed off;
    * `possibleCrossContactResidue`: supplier-declared possible cross-contact (`supplierCC`) of
      earlier runs not yet washed off. It is never promoted into a run's direct allergens; it
      bars free-from claims and must be disclosed by precautionary labeling (P9-06);
    * `belowLODHistory`: allergens washed to below the swab limit of detection (never erased);
    * `exposedUnknown`: whether an `.unknown` lot ever ran. -/
structure LineState where
  unmitigatedResidue : List Allergen
  possibleCrossContactResidue : List Allergen
  belowLODHistory : List Allergen
  exposedUnknown : Bool
  deriving Repr, DecidableEq

/-- Clean-start state. A schedule evaluated from `emptyLineState` assumes the line starts the
    shift verified clean (a trusted premise); chain shifts with `finalLineState` and
    `line_concat_iff_continue` instead. -/
def emptyLineState : LineState := ⟨[], [], [], false⟩

/-- SPEC name for the clean-start state. -/
abbrev LineState.empty : LineState := emptyLineState

/-- Effect of a changeover action. Dry brushing, a failed swab, `.none` and `.dedicatedLine`
    clear nothing; a passing validated wet wash moves the cleared allergens from
    `unmitigatedResidue` and `possibleCrossContactResidue` into `belowLODHistory` (below LOD,
    not absent). -/
def stepCleaning (st : LineState) : CleaningAction → LineState
  | .validatedWetWash cleared true =>
      { st with
        unmitigatedResidue := setDiff st.unmitigatedResidue cleared
        possibleCrossContactResidue := setDiff st.possibleCrossContactResidue cleared
        belowLODHistory :=
          setUnion st.belowLODHistory
            (st.unmitigatedResidue.filter (fun a => decide (a ∈ cleared)) ++
             st.possibleCrossContactResidue.filter (fun a => decide (a ∈ cleared))) }
  | _ => st

theorem stepCleaning_of_not_wash (st : LineState) (act : CleaningAction)
    (h : isEffectiveWash act = false) : stepCleaning st act = st := by
  cases act with
  | validatedWetWash c b => cases b <;> simp_all [isEffectiveWash, stepCleaning]
  | _ => rfl

theorem dryBrush_preserves_residue (st : LineState) : stepCleaning st .dryBrush = st := rfl

theorem failed_swab_preserves_residue (st : LineState) (cleared : List Allergen) :
    stepCleaning st (.validatedWetWash cleared false) = st := rfl

/-- Dry brushing leaves possible supplier cross-contact on the equipment. -/
theorem dryBrush_preserves_possible_cc (st : LineState) :
    (stepCleaning st .dryBrush).possibleCrossContactResidue = st.possibleCrossContactResidue :=
  rfl

/-- A passing wet wash moves cleared possible cross-contact into below-LOD history. -/
theorem wetWash_moves_possible_cc (st : LineState) (cleared : List Allergen) (a : Allergen)
    (hp : a ∈ st.possibleCrossContactResidue) (hc : a ∈ cleared) :
    a ∈ (stepCleaning st (.validatedWetWash cleared true)).belowLODHistory ∧
    a ∉ (stepCleaning st (.validatedWetWash cleared true)).possibleCrossContactResidue := by
  simp [stepCleaning, setUnion, setDiff, hp, hc]

/-- A passing wet wash records a cleared residue allergen as below LOD, not as never exposed. -/
theorem belowLOD_not_neverExposed (st : LineState) (cleared : List Allergen) (a : Allergen)
    (hres : a ∈ st.unmitigatedResidue) (hc : a ∈ cleared) :
    a ∈ (stepCleaning st (.validatedWetWash cleared true)).belowLODHistory ∧
    a ∉ (stepCleaning st (.validatedWetWash cleared true)).unmitigatedResidue := by
  simp [stepCleaning, setUnion, setDiff, hres, hc]

/-- Below-LOD history only grows. -/
theorem belowLOD_monotone (st : LineState) (act : CleaningAction) :
    SubSet st.belowLODHistory (stepCleaning st act).belowLODHistory := by
  intro a ha
  cases act with
  | validatedWetWash c b =>
      cases b
      · exact ha
      · simp [stepCleaning, setUnion, ha]
  | _ => exact ha

/-! ## Production runs and the rework genealogy DAG -/

structure ReworkEdge where
  parentRunId : Nat
  childRunId : Nat
  deriving Repr, DecidableEq

structure ProductionRun where
  runId : Nat
  line : String
  position : Nat
  sku : AllergenSKU
  declaredLabel : List Allergen
  /-- Precautionary allergen labeling ("may contain"). Never part of compliance. -/
  palDeclared : List Allergen
  cleaningBefore : CleaningAction
  reworkParents : List Nat
  topoRank : Nat
  deriving Repr, DecidableEq

def ProductionRun.edges (r : ProductionRun) : List ReworkEdge :=
  r.reworkParents.map (fun p => ⟨p, r.runId⟩)

def directOf (r : ProductionRun) : List Allergen :=
  match r.sku.profile with
  | .declared d _ => d
  | .unknown => []

def supplierOf (r : ProductionRun) : List Allergen :=
  match r.sku.profile with
  | .declared _ cc => cc
  | .unknown => []

def unknownOf (r : ProductionRun) : List Unit :=
  match r.sku.profile with
  | .declared _ _ => []
  | .unknown => [()]

def lookupRun (runs : List ProductionRun) (id : Nat) : Option ProductionRun :=
  runs.find? (fun r => r.runId == id)

/-- Bottom-up closure of a per-run attribute over rework parents, with fuel. -/
def closureAux {β : Type} (runs : List ProductionRun) (sel : ProductionRun → List β) :
    Nat → ProductionRun → List β
  | 0, r => sel r
  | n + 1, r =>
      sel r ++ r.reworkParents.flatMap (fun pid =>
        match lookupRun runs pid with
        | some p => closureAux runs sel n p
        | none => [])

/-- Fuel `topoRank + 1` suffices on a valid graph (ranks strictly decrease toward parents). -/
def closure {β : Type} (runs : List ProductionRun) (sel : ProductionRun → List β)
    (r : ProductionRun) : List β :=
  closureAux runs sel (r.topoRank + 1) r

def effectiveDirect (runs : List ProductionRun) (r : ProductionRun) : List Allergen :=
  closure runs directOf r

def effectiveSupplierCC (runs : List ProductionRun) (r : ProductionRun) : List Allergen :=
  closure runs supplierOf r

def effectiveUnknown (runs : List ProductionRun) (r : ProductionRun) : Bool :=
  !(closure runs unknownOf r).isEmpty

theorem sel_sub_closureAux {β : Type} (runs : List ProductionRun) (sel : ProductionRun → List β)
    (n : Nat) (r : ProductionRun) : ∀ b ∈ sel r, b ∈ closureAux runs sel n r := by
  intro b hb
  cases n with
  | zero => exact hb
  | succ n => exact List.mem_append_left _ hb

theorem closureAux_mono_succ {β : Type} (runs : List ProductionRun)
    (sel : ProductionRun → List β) :
    ∀ (n : Nat) (r : ProductionRun) (b : β),
      b ∈ closureAux runs sel n r → b ∈ closureAux runs sel (n + 1) r := by
  intro n
  induction n with
  | zero =>
      intro r b hb
      exact List.mem_append_left _ hb
  | succ n ih =>
      intro r b hb
      simp only [closureAux, List.mem_append, List.mem_flatMap] at hb ⊢
      rcases hb with hb | ⟨pid, hpid, hb⟩
      · exact Or.inl hb
      · refine Or.inr ⟨pid, hpid, ?_⟩
        cases hl : lookupRun runs pid with
        | none => simp [hl] at hb
        | some p =>
            simp only [hl] at hb ⊢
            exact ih p b hb

theorem closureAux_mono {β : Type} (runs : List ProductionRun) (sel : ProductionRun → List β)
    {n m : Nat} (h : n ≤ m) (r : ProductionRun) (b : β)
    (hb : b ∈ closureAux runs sel n r) : b ∈ closureAux runs sel m r := by
  induction h with
  | refl => exact hb
  | step _ ih => exact closureAux_mono_succ runs sel _ r b ih

/-- `(iv)` of SPEC §13.1: distinct run ids, every rework parent resolves to a run of strictly
    smaller topological rank (which makes the rework relation acyclic), and no run lists the same
    parent twice (P9-G02: duplicate parents would double the closure at every level). -/
def ReworkGraphValid (runs : List ProductionRun) : Prop :=
  (runs.map (·.runId)).Nodup ∧
  (∀ r ∈ runs, ∀ pid ∈ r.reworkParents,
    ∃ p, lookupRun runs pid = some p ∧ p.topoRank < r.topoRank) ∧
  ∀ r ∈ runs, r.reworkParents.Nodup

def parentOk (runs : List ProductionRun) (r : ProductionRun) (pid : Nat) : Bool :=
  match lookupRun runs pid with
  | some p => decide (p.topoRank < r.topoRank)
  | none => false

def checkReworkGraphValid (runs : List ProductionRun) : Bool :=
  decide ((runs.map (·.runId)).Nodup) && runs.all (fun r => r.reworkParents.all (parentOk runs r)) &&
  runs.all (fun r => decide r.reworkParents.Nodup)

theorem parentOk_iff (runs : List ProductionRun) (r : ProductionRun) (pid : Nat) :
    parentOk runs r pid = true ↔ ∃ p, lookupRun runs pid = some p ∧ p.topoRank < r.topoRank := by
  unfold parentOk
  cases lookupRun runs pid <;> simp

theorem checkReworkGraphValid_iff (runs : List ProductionRun) :
    checkReworkGraphValid runs = true ↔ ReworkGraphValid runs := by
  simp only [checkReworkGraphValid, ReworkGraphValid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, parentOk_iff, and_assoc]

theorem checkReworkGraphValid_sound {runs : List ProductionRun}
    (h : checkReworkGraphValid runs = true) : ReworkGraphValid runs :=
  (checkReworkGraphValid_iff runs).1 h

theorem lookupRun_self {runs : List ProductionRun} (hnd : (runs.map (·.runId)).Nodup)
    {r : ProductionRun} (hr : r ∈ runs) : lookupRun runs r.runId = some r := by
  induction runs with
  | nil => cases hr
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      unfold lookupRun
      rw [List.find?_cons]
      rcases List.mem_cons.1 hr with h | h
      · subst h; simp
      · have hne : (x.runId == r.runId) = false := by
          apply beq_false_of_ne
          intro heq
          exact hnd.1 ⟨r, h, heq.symm⟩
        rw [hne]
        exact ih hnd.2 h

/-- Rework reachability: `ReworkReachable runs a c` when run `a` is (transitively) reworked into
    run `c`. -/
inductive ReworkReachable (runs : List ProductionRun) : Nat → Nat → Prop
  | edge {r : ProductionRun} {pid : Nat} :
      r ∈ runs → pid ∈ r.reworkParents → ReworkReachable runs pid r.runId
  | trans {a b c : Nat} :
      ReworkReachable runs a b → ReworkReachable runs b c → ReworkReachable runs a c

theorem reach_source_exists {runs : List ProductionRun} (hv : ReworkGraphValid runs)
    {a c : Nat} (h : ReworkReachable runs a c) : ∃ p, lookupRun runs a = some p := by
  induction h with
  | edge hr hpid =>
      obtain ⟨p, hp, _⟩ := hv.2.1 _ hr _ hpid
      exact ⟨p, hp⟩
  | trans _ _ ih1 _ => exact ih1

theorem reach_target_exists {runs : List ProductionRun} (hv : ReworkGraphValid runs)
    {a c : Nat} (h : ReworkReachable runs a c) : ∃ r, lookupRun runs c = some r := by
  induction h with
  | edge hr _ => exact ⟨_, lookupRun_self hv.1 hr⟩
  | trans _ _ _ ih2 => exact ih2

theorem reach_closure_sound {β : Type} {runs : List ProductionRun} (sel : ProductionRun → List β)
    (hv : ReworkGraphValid runs) {a c : Nat} (h : ReworkReachable runs a c) :
    ∀ p r, lookupRun runs a = some p → lookupRun runs c = some r →
      (∀ b ∈ closure runs sel p, b ∈ closure runs sel r) ∧ p.topoRank < r.topoRank := by
  induction h with
  | @edge r' pid hr' hpid =>
      intro p r hp hr
      have hself := lookupRun_self hv.1 hr'
      rw [hself] at hr
      cases hr
      obtain ⟨p', hp', hlt⟩ := hv.2.1 _ hr' _ hpid
      rw [hp] at hp'
      cases hp'
      refine ⟨?_, hlt⟩
      intro b hb
      have hb' : b ∈ closureAux runs sel r'.topoRank p :=
        closureAux_mono runs sel (by omega) p b hb
      unfold closure
      simp only [closureAux, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨pid, hpid, by simp only [hp]; exact hb'⟩
  | @trans a b c h1 _ ih1 ih2 =>
      intro p r hp hr
      obtain ⟨q, hq⟩ := reach_target_exists hv h1
      obtain ⟨s1, t1⟩ := ih1 p q hp hq
      obtain ⟨s2, t2⟩ := ih2 q r hq hr
      exact ⟨fun x hx => s2 x (s1 x hx), Nat.lt_trans t1 t2⟩

/-- The rework relation of a valid graph is irreflexive (acyclic). -/
theorem acyclic_irrefl {runs : List ProductionRun} (h : checkReworkGraphValid runs = true) :
    ∀ id, ¬ ReworkReachable runs id id := by
  intro id hr
  have hv := checkReworkGraphValid_sound h
  obtain ⟨p, hp⟩ := reach_source_exists hv hr
  have := (reach_closure_sound directOf hv hr p p hp hp).2
  exact Nat.lt_irrefl _ this

/-- Multi-hop rework carries every ancestor's direct allergens, supplier cross-contact and
    `.unknown` flag to every downstream run. -/
theorem rework_transitive_sound {runs : List ProductionRun} (h : checkReworkGraphValid runs = true)
    {p r : ProductionRun} (hp : p ∈ runs) (hr : r ∈ runs)
    (hreach : ReworkReachable runs p.runId r.runId) :
    SubSet (directOf p) (effectiveDirect runs r) ∧
    SubSet (supplierOf p) (effectiveSupplierCC runs r) ∧
    (p.sku.profile = .unknown → effectiveUnknown runs r = true) := by
  have hv := checkReworkGraphValid_sound h
  have lp := lookupRun_self hv.1 hp
  have lr := lookupRun_self hv.1 hr
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact (reach_closure_sound directOf hv hreach p r lp lr).1 a
      (sel_sub_closureAux runs directOf _ p a ha)
  · intro a ha
    exact (reach_closure_sound supplierOf hv hreach p r lp lr).1 a
      (sel_sub_closureAux runs supplierOf _ p a ha)
  · intro hu
    have hmem : () ∈ unknownOf p := by simp [unknownOf, hu]
    have := (reach_closure_sound unknownOf hv hreach p r lp lr).1 ()
      (sel_sub_closureAux runs unknownOf _ p () hmem)
    unfold effectiveUnknown
    cases hc : closure runs unknownOf r with
    | nil => rw [hc] at this; cases this
    | cons _ _ => rfl

theorem direct_sub_effective (runs : List ProductionRun) (r : ProductionRun) :
    SubSet (directOf r) (effectiveDirect runs r) :=
  sel_sub_closureAux runs directOf _ r

/-! ## Per-run compliance (21 CFR § 117.135) and line simulation -/

/-- Supplier-declared possible cross-contact that is not already an effective direct
    ingredient of the run (a direct allergen is declared under rule (ii), never as
    "may contain"). -/
def unresolvedSupplierCC (runs : List ProductionRun) (r : ProductionRun) : List Allergen :=
  setDiff (effectiveSupplierCC runs r) (effectiveDirect runs r)

/-- Possible exposure of a run (its supplier cross-contact plus possible cross-contact carried
    on the equipment) that is not already an effective direct ingredient (P9-GATE3-R01). -/
def unresolvedPossibleExposure (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) : List Allergen :=
  setDiff (effectiveSupplierCC runs r ++ st.possibleCrossContactResidue) (effectiveDirect runs r)

/-- Label consistency (P9-04, scoped by P9-GATE3-R01). Three things are kept apart:
    (a) voluntary FDA precautionary allergen labeling (Edition 5, D.11–D.15, non-binding): a
        "may contain" statement must be truthful (21 U.S.C. § 343(a)) and never replaces a
        § 343(w) declaration, so it never names an effective direct ingredient, and a
        free-from claim never contradicts the "Contains" label or the "may contain" statement;
    (b) conservative internal plant labeling policy: unresolved supplier cross-contact (not
        already a direct ingredient) is disclosed by "may contain";
    (c) independent hazard assessment and 21 CFR § 117.135 preventive controls, which are not
        modeled: a "may contain" statement alone is not proof of adequate physical risk
        control.
    WR-09 (Bryan Decision 1): no allergen is named by both the "Contains" statement and the
    "may contain" statement (a simultaneous "Contains milk" and "May contain milk" is
    contradictory, FDA Edition 5 D.14 under 21 U.S.C. § 343(a)), and the "Contains" statement
    names only effective direct allergens (no unmodeled extra direct declarations). Together
    with rule (ii) of `RunCompliant` this makes `declaredLabel` and `effectiveDirect` equal as
    sets on every compliant run. -/
def LabelConsistent (runs : List ProductionRun) (r : ProductionRun) : Prop :=
  DisjointSet r.sku.freeFromClaims (r.declaredLabel ++ r.palDeclared) ∧
  DisjointSet r.palDeclared (effectiveDirect runs r) ∧
  SubSet (unresolvedSupplierCC runs r) r.palDeclared ∧
  DisjointSet r.declaredLabel r.palDeclared ∧
  SubSet r.declaredLabel (effectiveDirect runs r)

def checkLabelConsistent (runs : List ProductionRun) (r : ProductionRun) : Bool :=
  checkDisjoint r.sku.freeFromClaims (r.declaredLabel ++ r.palDeclared) &&
  checkDisjoint r.palDeclared (effectiveDirect runs r) &&
  checkSubSet (unresolvedSupplierCC runs r) r.palDeclared &&
  checkDisjoint r.declaredLabel r.palDeclared &&
  checkSubSet r.declaredLabel (effectiveDirect runs r)

theorem checkLabelConsistent_iff (runs : List ProductionRun) (r : ProductionRun) :
    checkLabelConsistent runs r = true ↔ LabelConsistent runs r := by
  simp only [checkLabelConsistent, LabelConsistent, Bool.and_eq_true, checkSubSet_iff,
    checkDisjoint_iff, and_assoc]

/-- Cross-contact safety (21 CFR § 117.135(c)(2)(i), (c)(3)), deliberately independent of the
    run's `declaredLabel` and `palDeclared`: no unknown ancestry or exposure, all unmitigated
    residue is among the run's own effective direct allergens, and free-from claims are disjoint
    from every allergen that is or may be present (direct, supplier cross-contact, unmitigated
    residue, possible cross-contact carried on the equipment, below-LOD history). -/
def CrossContactSafe (runs : List ProductionRun) (st : LineState) (r : ProductionRun) : Prop :=
  effectiveUnknown runs r = false ∧ st.exposedUnknown = false ∧
  SubSet st.unmitigatedResidue (effectiveDirect runs r) ∧
  DisjointSet r.sku.freeFromClaims
    (effectiveDirect runs r ++ effectiveSupplierCC runs r ++ st.unmitigatedResidue ++
      st.possibleCrossContactResidue ++ st.belowLODHistory)

def checkCrossContactSafe (runs : List ProductionRun) (st : LineState) (r : ProductionRun) :
    Bool :=
  !effectiveUnknown runs r && !st.exposedUnknown &&
  checkSubSet st.unmitigatedResidue (effectiveDirect runs r) &&
  checkDisjoint r.sku.freeFromClaims
    (effectiveDirect runs r ++ effectiveSupplierCC runs r ++ st.unmitigatedResidue ++
      st.possibleCrossContactResidue ++ st.belowLODHistory)

theorem checkCrossContactSafe_iff (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) : checkCrossContactSafe runs st r = true ↔ CrossContactSafe runs st r := by
  simp only [checkCrossContactSafe, CrossContactSafe, Bool.and_eq_true, Bool.not_eq_true',
    checkSubSet_iff, checkDisjoint_iff, and_assoc]

/-- `RunCompliant runs st r`, where `st` is the line state after the changeover action (just
    before the run):
    (v) no `.unknown` ancestry and no unknown exposure on the line;
    (ii) every effective direct allergen is on the label (21 U.S.C. § 343(w);
        21 CFR § 117.135(c)(2)(ii));
    (i) all unmitigated residue is among the run's own effective direct allergens
        (21 CFR § 117.135(c)(2)(i)), independent of `palDeclared`;
    (iii) free-from claims are disjoint from effective direct, supplier cross-contact,
        unmitigated residue, possible cross-contact residue and below-LOD history;
    (vi) unresolved possible exposure (supplier cross-contact and possible cross-contact carried
        on the equipment, minus the run's own effective direct allergens) is disclosed by
        "may contain" labeling, a conservative internal plant policy (P9-06, P9-GATE3-R01;
        possible exposure is never promoted to a direct allergen, and the statement is not
        proof of physical risk control);
    (vii) `LabelConsistent`. -/
def RunCompliant (runs : List ProductionRun) (st : LineState) (r : ProductionRun) : Prop :=
  effectiveUnknown runs r = false ∧ st.exposedUnknown = false ∧
  SubSet (effectiveDirect runs r) r.declaredLabel ∧
  SubSet st.unmitigatedResidue (effectiveDirect runs r) ∧
  DisjointSet r.sku.freeFromClaims
    (effectiveDirect runs r ++ effectiveSupplierCC runs r ++ st.unmitigatedResidue ++
      st.possibleCrossContactResidue ++ st.belowLODHistory) ∧
  SubSet (unresolvedPossibleExposure runs st r) r.palDeclared ∧
  LabelConsistent runs r

def checkRunCompliant (runs : List ProductionRun) (st : LineState) (r : ProductionRun) : Bool :=
  !effectiveUnknown runs r && !st.exposedUnknown &&
  checkSubSet (effectiveDirect runs r) r.declaredLabel &&
  checkSubSet st.unmitigatedResidue (effectiveDirect runs r) &&
  checkDisjoint r.sku.freeFromClaims
    (effectiveDirect runs r ++ effectiveSupplierCC runs r ++ st.unmitigatedResidue ++
      st.possibleCrossContactResidue ++ st.belowLODHistory) &&
  checkSubSet (unresolvedPossibleExposure runs st r) r.palDeclared &&
  checkLabelConsistent runs r

theorem checkRunCompliant_iff (runs : List ProductionRun) (st : LineState) (r : ProductionRun) :
    checkRunCompliant runs st r = true ↔ RunCompliant runs st r := by
  simp only [checkRunCompliant, RunCompliant, Bool.and_eq_true, Bool.not_eq_true',
    checkSubSet_iff, checkDisjoint_iff, checkLabelConsistent_iff, and_assoc]

/-- The canonical labeling of a run: "Contains" exactly its effective direct allergens and
    "may contain" exactly its unresolved possible exposure. -/
def palWitness (runs : List ProductionRun) (st : LineState) (r : ProductionRun) :
    ProductionRun :=
  { r with declaredLabel := effectiveDirect runs r,
           palDeclared := unresolvedPossibleExposure runs st r }

/-- Non-deadlock (P9-GATE3-R01): whenever a run is cross-contact safe, labeling it with exactly
    its effective direct allergens and a "may contain" statement for exactly its unresolved
    possible exposure makes it compliant. So the labeling rules never contradict each other. -/
theorem runCompliant_pal_witness (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (h : CrossContactSafe runs st r) :
    RunCompliant runs st (palWitness runs st r) := by
  have hd : effectiveDirect runs (palWitness runs st r) = effectiveDirect runs r := by
    unfold palWitness effectiveDirect closure; rfl
  have hs : effectiveSupplierCC runs (palWitness runs st r) = effectiveSupplierCC runs r := by
    unfold palWitness effectiveSupplierCC closure; rfl
  have hu : effectiveUnknown runs (palWitness runs st r) = effectiveUnknown runs r := by
    unfold palWitness effectiveUnknown closure; rfl
  obtain ⟨hu0, hx, hres, hdis⟩ := h
  unfold RunCompliant LabelConsistent unresolvedSupplierCC
  rw [hd, hs, hu]
  unfold palWitness
  unfold unresolvedPossibleExposure
  refine ⟨hu0, hx, fun _ h => h, hres, hdis, fun _ h => h, ?_, ?_, ?_, ?_, ?_⟩
  · intro a hf hm
    rcases List.mem_append.1 hm with h1 | h1
    · exact hdis a hf (by simp [h1])
    · rw [mem_setDiff_iff, List.mem_append] at h1
      rcases h1.1 with h2 | h2
      · exact hdis a hf (by simp [h2])
      · exact hdis a hf (by simp [h2])
  · intro a hp he
    exact (mem_setDiff_iff.1 hp).2 he
  · intro a ha
    rw [mem_setDiff_iff] at ha ⊢
    exact ⟨List.mem_append_left _ ha.1, ha.2⟩
  · intro a he hp
    exact (mem_setDiff_iff.1 hp).2 he
  · exact fun _ h => h

/-- WR-09: on a compliant run, "Contains" and "may contain" never name the same allergen. -/
theorem runCompliant_label_pal_disjoint {runs : List ProductionRun} {st : LineState}
    {r : ProductionRun} (h : RunCompliant runs st r) :
    DisjointSet r.declaredLabel r.palDeclared :=
  h.2.2.2.2.2.2.2.2.2.1

/-- WR-09: on a compliant run, the "Contains" statement lists exactly the effective direct
    allergens (as sets). -/
theorem runCompliant_label_exact {runs : List ProductionRun} {st : LineState}
    {r : ProductionRun} (h : RunCompliant runs st r) :
    SubSet r.declaredLabel (effectiveDirect runs r) ∧
      SubSet (effectiveDirect runs r) r.declaredLabel :=
  ⟨h.2.2.2.2.2.2.2.2.2.2, h.2.2.1⟩

theorem checkRunCompliant_label_pal_disjoint {runs : List ProductionRun} {st : LineState}
    {r : ProductionRun} (h : checkRunCompliant runs st r = true) :
    checkDisjoint r.declaredLabel r.palDeclared = true :=
  (checkDisjoint_iff _ _).2 (runCompliant_label_pal_disjoint ((checkRunCompliant_iff _ _ _).1 h))

/-- Labeling is always satisfiable for a cross-contact-safe run. -/
theorem runCompliant_satisfiable (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (h : CrossContactSafe runs st r) :
    ∃ lbl pal : List Allergen,
      RunCompliant runs st { r with declaredLabel := lbl, palDeclared := pal } :=
  ⟨_, _, runCompliant_pal_witness runs st r h⟩

theorem labelConsistent_satisfiable (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (h : CrossContactSafe runs st r) :
    LabelConsistent runs (palWitness runs st r) :=
  (runCompliant_pal_witness runs st r h).2.2.2.2.2.2

/-- Decidable form of the non-deadlock witness. -/
theorem checkRunCompliant_pal_witness (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (h : checkCrossContactSafe runs st r = true) :
    checkRunCompliant runs st (palWitness runs st r) = true :=
  (checkRunCompliant_iff _ _ _).2
    (runCompliant_pal_witness runs st r ((checkCrossContactSafe_iff _ _ _).1 h))

/-- A compliant run is cross-contact safe. -/
theorem checkRunCompliant_crossContactSafe {runs : List ProductionRun} {st : LineState}
    {r : ProductionRun} (h : checkRunCompliant runs st r = true) :
    checkCrossContactSafe runs st r = true := by
  have h' := (checkRunCompliant_iff runs st r).1 h
  exact (checkCrossContactSafe_iff runs st r).2 ⟨h'.1, h'.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩

/-- State after a run: its effective direct allergens join the unmitigated residue and its
    effective supplier cross-contact joins the possible cross-contact residue. -/
def afterRun (runs : List ProductionRun) (st : LineState) (r : ProductionRun) : LineState :=
  { st with
    unmitigatedResidue := setUnion st.unmitigatedResidue (effectiveDirect runs r)
    possibleCrossContactResidue :=
      setUnion st.possibleCrossContactResidue (effectiveSupplierCC runs r)
    exposedUnknown := st.exposedUnknown || effectiveUnknown runs r }

theorem afterRun_possible_cc (runs : List ProductionRun) (st : LineState) (r : ProductionRun) :
    SubSet (effectiveSupplierCC runs r) (afterRun runs st r).possibleCrossContactResidue :=
  fun _ h => List.mem_append_right _ h

/-- Possible supplier cross-contact left on the equipment (not removed by a passing validated
    wet wash) blocks a downstream free-from claim on that allergen. -/
theorem unwashed_supplier_cc_blocks_free_from (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (a : Allergen) (hp : a ∈ st.possibleCrossContactResidue)
    (hf : a ∈ r.sku.freeFromClaims) : checkRunCompliant runs st r = false := by
  cases hc : checkRunCompliant runs st r
  · rfl
  · exfalso
    have hd := ((checkRunCompliant_iff runs st r).1 hc).2.2.2.2.1
    exact hd a hf (by simp [hp])

/-- Dry brushing between runs leaves the possible cross-contact in place, so the downstream
    free-from claim still fails. -/
theorem dryBrush_supplier_cc_blocks_free_from (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (a : Allergen) (hp : a ∈ st.possibleCrossContactResidue)
    (hf : a ∈ r.sku.freeFromClaims) :
    checkRunCompliant runs (stepCleaning st .dryBrush) r = false :=
  unwashed_supplier_cc_blocks_free_from runs _ r a hp hf

/-- Simulate one line, in order, from state `st`. -/
def checkLineFrom (runs : List ProductionRun) : LineState → List ProductionRun → Bool
  | _, [] => true
  | st, r :: rest =>
      checkRunCompliant runs (stepCleaning st r.cleaningBefore) r &&
      checkLineFrom runs (afterRun runs (stepCleaning st r.cleaningBefore) r) rest

def LineSafe (runs : List ProductionRun) : LineState → List ProductionRun → Prop
  | _, [] => True
  | st, r :: rest =>
      RunCompliant runs (stepCleaning st r.cleaningBefore) r ∧
      LineSafe runs (afterRun runs (stepCleaning st r.cleaningBefore) r) rest

theorem checkLineFrom_iff (runs : List ProductionRun) :
    ∀ (st : LineState) (xs : List ProductionRun),
      checkLineFrom runs st xs = true ↔ LineSafe runs st xs := by
  intro st xs
  induction xs generalizing st with
  | nil => simp [checkLineFrom, LineSafe]
  | cons r rest ih =>
      simp only [checkLineFrom, LineSafe, Bool.and_eq_true, checkRunCompliant_iff, ih]

/-- Runs of one line, in list order. -/
def lineRuns (runs : List ProductionRun) (ln : String) : List ProductionRun :=
  runs.filter (fun r => r.line == ln)

def checkPositionsIncreasing : List ProductionRun → Bool
  | a :: b :: t => decide (a.position < b.position) && checkPositionsIncreasing (b :: t)
  | _ => true

/-- Same-line causal rework (P9-01): a rework parent on the same line as its child runs
    strictly earlier on that line. Cross-line rework is permitted. -/
def SameLineReworkCausal (runs : List ProductionRun) : Prop :=
  ∀ r ∈ runs, ∀ pid ∈ r.reworkParents, ∀ p,
    lookupRun runs pid = some p → p.line = r.line → p.position < r.position

def checkSameLineReworkCausal (runs : List ProductionRun) : Bool :=
  runs.all fun r =>
    r.reworkParents.all fun pid =>
      match lookupRun runs pid with
      | some p => !(p.line == r.line) || decide (p.position < r.position)
      | none => true

theorem checkSameLineReworkCausal_iff (runs : List ProductionRun) :
    checkSameLineReworkCausal runs = true ↔ SameLineReworkCausal runs := by
  unfold checkSameLineReworkCausal SameLineReworkCausal
  simp only [List.all_eq_true]
  constructor
  · intro h r hr pid hpid p hp hl
    have := h r hr pid hpid
    rw [hp] at this
    simpa [hl] using this
  · intro h r hr pid hpid
    cases hp : lookupRun runs pid with
    | none => rfl
    | some p =>
        by_cases hl : p.line = r.line
        · simp [hl, h r hr pid hpid p hp hl]
        · simp [hl]

/-! ### Combined causality (WR-01)

Two relations each force one run to happen before another: same-line production order
(`u.line = v.line ∧ u.position < v.position`) and rework ancestry (a resolved parent happens
before its child). `SameLineReworkCausal` checks only direct same-line parent edges, so a cycle
that leaves a line through rework and comes back (`A0 → A1` by position, `A1 → B0 → A0` by
rework) passed. `CombinedCausalOrder` asks for one discrete happens-before ordering `t` that
respects both relations at once; no wall-clock timestamps are involved. -/

/-- One discrete execution order respecting both precedence relations. -/
def CombinedCausalOrder (runs : List ProductionRun) : Prop :=
  ∃ t : Nat → Nat,
    (∀ r ∈ runs, ∀ pid ∈ r.reworkParents, ∀ p ∈ runs,
      lookupRun runs pid = some p → t p.runId < t r.runId) ∧
    (∀ u ∈ runs, ∀ v ∈ runs, u.line = v.line → u.position < v.position →
      t u.runId < t v.runId)

/-- Every happens-before edge as a pair of run ids: same-line order, then resolved rework. -/
def combinedEdges (runs : List ProductionRun) : List (Nat × Nat) :=
  (runs.flatMap fun u =>
    (runs.filter fun v => u.line == v.line && decide (u.position < v.position)).map
      fun v => (u.runId, v.runId)) ++
  runs.flatMap fun r =>
    r.reworkParents.filterMap fun pid => (lookupRun runs pid).map fun p => (p.runId, r.runId)

/-- Kahn peel: each round assigns the current round number to every remaining id with no
    incoming edge from a remaining id, then removes them. Ids left on a cycle are never
    assigned. -/
def kahnPeel (es : List (Nat × Nat)) :
    Nat → Nat → List Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, acc => acc
  | fuel + 1, k, rem, acc =>
      let ready := rem.filter fun v => !(es.any fun e => e.2 == v && rem.contains e.1)
      if ready.isEmpty then acc
      else kahnPeel es fuel (k + 1) (rem.filter fun v => !ready.contains v)
        (acc ++ ready.map fun v => (v, k))

/-- Peel rank of a run id (`0` if never assigned). -/
def rankOf (ranks : List (Nat × Nat)) (id : Nat) : Nat :=
  match ranks.find? (fun e => e.1 == id) with
  | some e => e.2
  | none => 0

def combinedRanks (runs : List ProductionRun) : List (Nat × Nat) :=
  kahnPeel (combinedEdges runs) (runs.length + 1) 0 (runs.map (·.runId)) []

/-- Checks a candidate order `t` against both relations directly. -/
def checkCausalTimes (runs : List ProductionRun) (t : Nat → Nat) : Bool :=
  (runs.all fun r => r.reworkParents.all fun pid =>
    match lookupRun runs pid with
    | some p => decide (t p.runId < t r.runId)
    | none => true) &&
  runs.all fun u => runs.all fun v =>
    !(u.line == v.line && decide (u.position < v.position)) || decide (t u.runId < t v.runId)

/-- The peel ranks are computed by Kahn's algorithm and then checked edge by edge, so soundness
    rests only on the check. A cycle leaves some edge without a strictly increasing rank. -/
def checkCombinedAcyclic (runs : List ProductionRun) : Bool :=
  checkCausalTimes runs (rankOf (combinedRanks runs))

theorem checkCausalTimes_sound {runs : List ProductionRun} {t : Nat → Nat}
    (h : checkCausalTimes runs t = true) :
    (∀ r ∈ runs, ∀ pid ∈ r.reworkParents, ∀ p ∈ runs,
      lookupRun runs pid = some p → t p.runId < t r.runId) ∧
    (∀ u ∈ runs, ∀ v ∈ runs, u.line = v.line → u.position < v.position →
      t u.runId < t v.runId) := by
  simp only [checkCausalTimes, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun r hr pid hpid p _ hl => ?_, fun u hu v hv hline hpos => ?_⟩
  · have := h.1 r hr pid hpid
    rw [hl] at this
    simpa using this
  · have := h.2 u hu v hv
    simpa [hline, hpos] using this

/-- WR-01 soundness: a passing check yields one discrete order respecting same-line production
    order and rework ancestry together. No other hypothesis is needed. -/
theorem checkCombinedAcyclic_sound {runs : List ProductionRun}
    (ha : checkCombinedAcyclic runs = true) : CombinedCausalOrder runs :=
  ⟨_, checkCausalTimes_sound ha⟩

/-- Transitive happens-before generated by same-line order and resolved rework edges. -/
inductive CausalPrecedes (runs : List ProductionRun) : ProductionRun → ProductionRun → Prop
  | line {u v : ProductionRun} : u ∈ runs → v ∈ runs → u.line = v.line →
      u.position < v.position → CausalPrecedes runs u v
  | rework {p r : ProductionRun} (pid : Nat) : r ∈ runs → p ∈ runs → pid ∈ r.reworkParents →
      lookupRun runs pid = some p → CausalPrecedes runs p r
  | trans {a b c : ProductionRun} : CausalPrecedes runs a b → CausalPrecedes runs b c →
      CausalPrecedes runs a c

theorem causalPrecedes_lt {runs : List ProductionRun} {t : Nat → Nat}
    (hw : ∀ r ∈ runs, ∀ pid ∈ r.reworkParents, ∀ p ∈ runs,
      lookupRun runs pid = some p → t p.runId < t r.runId)
    (hl : ∀ u ∈ runs, ∀ v ∈ runs, u.line = v.line → u.position < v.position →
      t u.runId < t v.runId) {a b : ProductionRun} (h : CausalPrecedes runs a b) :
    t a.runId < t b.runId := by
  induction h with
  | line hu hv hline hpos => exact hl _ hu _ hv hline hpos
  | rework pid hr hp hpid hlk => exact hw _ hr pid hpid _ hp hlk
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- No run happens before itself: the combined relation has no cycle of any length. -/
theorem combinedCausal_no_cycle {runs : List ProductionRun} (h : CombinedCausalOrder runs)
    (a : ProductionRun) : ¬ CausalPrecedes runs a a := by
  intro hc
  obtain ⟨t, hw, hl⟩ := h
  exact Nat.lt_irrefl _ (causalPrecedes_lt hw hl hc)

/-- The two-hop case: a rework parent cannot run later on the child's own line. -/
theorem combinedCausal_no_two_cycle {runs : List ProductionRun} (h : CombinedCausalOrder runs)
    {u v : ProductionRun} (hu : u ∈ runs) (hv : v ∈ runs) (hline : u.line = v.line)
    (hpos : u.position < v.position) (hpid : v.runId ∈ u.reworkParents)
    (hlk : lookupRun runs v.runId = some v) : False :=
  combinedCausal_no_cycle h u
    (.trans (.line hu hv hline hpos) (.rework v.runId hu hv hpid hlk))

/-- Valid inputs: a valid acyclic rework graph (distinct ids, resolvable lower-rank parents, no
    duplicate parents), no `.unknown` ancestry anywhere, strictly increasing positions on every
    line (so list order is line order), same-line causal rework, and (WR-01) one discrete
    happens-before order across same-line order and cross-line rework together. -/
def checkScheduleInputsValid (runs : List ProductionRun) : Bool :=
  checkReworkGraphValid runs &&
  runs.all (fun r => !effectiveUnknown runs r) &&
  runs.all (fun r => checkPositionsIncreasing (lineRuns runs r.line)) &&
  checkSameLineReworkCausal runs &&
  checkCombinedAcyclic runs

/-- Valid schedule inputs carry a combined causal order (WR-01). -/
theorem checkScheduleInputsValid_combinedCausal {runs : List ProductionRun}
    (h : checkScheduleInputsValid runs = true) : CombinedCausalOrder runs := by
  simp only [checkScheduleInputsValid, Bool.and_eq_true] at h
  exact checkCombinedAcyclic_sound h.2

def checkScheduleSafe (runs : List ProductionRun) : Bool :=
  checkScheduleInputsValid runs &&
  runs.all (fun r => checkLineFrom runs emptyLineState (lineRuns runs r.line))

def ScheduleSafe (runs : List ProductionRun) : Prop :=
  checkScheduleInputsValid runs = true ∧
  ∀ r ∈ runs, LineSafe runs emptyLineState (lineRuns runs r.line)

theorem checkScheduleSafe_iff (runs : List ProductionRun) :
    checkScheduleSafe runs = true ↔ ScheduleSafe runs := by
  simp only [checkScheduleSafe, ScheduleSafe, Bool.and_eq_true, List.all_eq_true,
    checkLineFrom_iff]

def evaluateSchedule (runs : List ProductionRun) : AllergenVerdict :=
  if !checkScheduleInputsValid runs then .invalid
  else if checkScheduleSafe runs then .verified
  else .indeterminate

theorem evaluateSchedule_invalid_iff (runs : List ProductionRun) :
    evaluateSchedule runs = .invalid ↔ checkScheduleInputsValid runs = false := by
  unfold evaluateSchedule
  cases h1 : checkScheduleInputsValid runs <;> cases h2 : checkScheduleSafe runs <;> simp

theorem evaluateSchedule_verified_sound {runs : List ProductionRun}
    (h : evaluateSchedule runs = .verified) :
    ScheduleSafe runs ∧ ReworkGraphValid runs := by
  unfold evaluateSchedule at h
  cases h1 : checkScheduleInputsValid runs <;> cases h2 : checkScheduleSafe runs <;>
    simp [h1, h2] at h
  refine ⟨(checkScheduleSafe_iff runs).1 h2, ?_⟩
  simp only [checkScheduleInputsValid, Bool.and_eq_true] at h1
  exact checkReworkGraphValid_sound h1.1.1.1.1

/-- Precautionary allergen labeling never changes cross-contact safety. (Since Gate 3 the full
    `checkRunCompliant` also checks label consistency, which does read `palDeclared`; the
    cross-contact half is stated on `checkCrossContactSafe`.) -/
theorem pal_does_not_excuse_cross_contact (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (pal : List Allergen) :
    checkCrossContactSafe runs st { r with palDeclared := pal } =
      checkCrossContactSafe runs st r := by
  have hd : effectiveDirect runs { r with palDeclared := pal } = effectiveDirect runs r := by
    unfold effectiveDirect closure; rfl
  have hs : effectiveSupplierCC runs { r with palDeclared := pal } = effectiveSupplierCC runs r := by
    unfold effectiveSupplierCC closure; rfl
  have hu : effectiveUnknown runs { r with palDeclared := pal } = effectiveUnknown runs r := by
    unfold effectiveUnknown closure; rfl
  simp only [checkCrossContactSafe, hd, hs, hu]

/-- The declared "Contains" label never changes cross-contact safety. -/
theorem label_does_not_excuse_cross_contact (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (lbl : List Allergen) :
    checkCrossContactSafe runs st { r with declaredLabel := lbl } =
      checkCrossContactSafe runs st r := by
  have hd : effectiveDirect runs { r with declaredLabel := lbl } = effectiveDirect runs r := by
    unfold effectiveDirect closure; rfl
  have hs : effectiveSupplierCC runs { r with declaredLabel := lbl } =
      effectiveSupplierCC runs r := by
    unfold effectiveSupplierCC closure; rfl
  have hu : effectiveUnknown runs { r with declaredLabel := lbl } = effectiveUnknown runs r := by
    unfold effectiveUnknown closure; rfl
  simp only [checkCrossContactSafe, hd, hs, hu]

/-- Unmitigated cross-contact fails whatever the "may contain" statement says. -/
theorem pal_cannot_cover_residue (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (pal : List Allergen)
    (h : ¬ SubSet st.unmitigatedResidue (effectiveDirect runs r)) :
    checkRunCompliant runs st { r with palDeclared := pal } = false := by
  have hd : effectiveDirect runs { r with palDeclared := pal } = effectiveDirect runs r := by
    unfold effectiveDirect closure; rfl
  cases hc : checkRunCompliant runs st { r with palDeclared := pal }
  · rfl
  · have := ((checkRunCompliant_iff runs st _).1 hc).2.2.2.1
    rw [hd] at this
    exact absurd this h

/-! ## Strict dedicated-line semantics -/

/-- Line state just before the run equal (as a whole record, P9-G01) to `target`. -/
def lineStateBeforeAux (runs : List ProductionRun) (target : ProductionRun) :
    LineState → List ProductionRun → Option LineState
  | _, [] => none
  | st, r :: rest =>
      if r == target then some (stepCleaning st r.cleaningBefore)
      else lineStateBeforeAux runs target (afterRun runs (stepCleaning st r.cleaningBefore) r) rest

/-- Line state just before run `r` (after its changeover action); `none` unless `r` itself is
    in the schedule. -/
def runStateBefore (runs : List ProductionRun) (r : ProductionRun) : Option LineState :=
  lineStateBeforeAux runs r emptyLineState (lineRuns runs r.line)

/-- A run is strictly dedicated-free when the schedule inputs are valid, its line simulates
    safely, and its line state before it is completely empty: no unmitigated residue, no
    possible cross-contact residue and no below-LOD history (a washed line is not a dedicated
    line). -/
def checkRunStrictDedicatedFree (runs : List ProductionRun) (r : ProductionRun) : Bool :=
  checkScheduleInputsValid runs && checkLineFrom runs emptyLineState (lineRuns runs r.line) &&
  match runStateBefore runs r with
  | some st =>
      st.unmitigatedResidue.isEmpty && st.possibleCrossContactResidue.isEmpty &&
      st.belowLODHistory.isEmpty && !st.exposedUnknown
  | none => false

/-- SPEC §13 name for the per-run strict check. -/
abbrev checkStrictDedicatedFree := checkRunStrictDedicatedFree

def StrictDedicatedSafe (runs : List ProductionRun) : Prop :=
  ScheduleSafe runs ∧
  ∀ r ∈ runs, r.cleaningBefore = .dedicatedLine →
    ∃ st, runStateBefore runs r = some st ∧ st.unmitigatedResidue = [] ∧
      st.possibleCrossContactResidue = [] ∧ st.belowLODHistory = []

def checkStrictDedicatedSafe (runs : List ProductionRun) : Bool :=
  checkScheduleSafe runs &&
  runs.all (fun r =>
    match r.cleaningBefore with
    | .dedicatedLine => checkRunStrictDedicatedFree runs r
    | _ => true)

theorem checkRunStrictDedicatedFree_sound {runs : List ProductionRun} {r : ProductionRun}
    (h : checkRunStrictDedicatedFree runs r = true) :
    checkScheduleInputsValid runs = true ∧
    ∃ st, runStateBefore runs r = some st ∧ st.unmitigatedResidue = [] ∧
      st.possibleCrossContactResidue = [] ∧ st.belowLODHistory = [] := by
  unfold checkRunStrictDedicatedFree at h
  cases hs : runStateBefore runs r with
  | none => rw [hs] at h; simp at h
  | some st =>
      rw [hs] at h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact ⟨h.1.1, st, rfl, h.2.1.1.1, h.2.1.1.2, h.2.1.2⟩

/-- A run not in the schedule (e.g. a forged record reusing a scheduled run id) is never
    strictly dedicated-free. -/
theorem strictDedicatedFree_requires_member {runs : List ProductionRun} {r : ProductionRun}
    (h : checkRunStrictDedicatedFree runs r = true) : r ∈ runs := by
  have hsome : ∀ (xs : List ProductionRun) (st : LineState) (o : LineState),
      lineStateBeforeAux runs r st xs = some o → r ∈ xs := by
    intro xs
    induction xs with
    | nil => intro st o h; simp [lineStateBeforeAux] at h
    | cons x xs ih =>
        intro st o h
        unfold lineStateBeforeAux at h
        by_cases hx : x = r
        · subst hx; exact List.mem_cons_self ..
        · simp only [beq_iff_eq, hx, ite_false] at h
          exact List.mem_cons_of_mem _ (ih _ _ h)
  obtain ⟨_, st, hs, _⟩ := checkRunStrictDedicatedFree_sound h
  have := hsome _ _ _ hs
  unfold lineRuns at this
  exact (List.mem_filter.1 this).1

theorem checkStrictDedicatedSafe_sound {runs : List ProductionRun}
    (h : checkStrictDedicatedSafe runs = true) : StrictDedicatedSafe runs := by
  unfold checkStrictDedicatedSafe at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨(checkScheduleSafe_iff runs).1 h.1, ?_⟩
  intro r hr hd
  have := h.2 r hr
  rw [hd] at this
  exact (checkRunStrictDedicatedFree_sound this).2

/-! ## Changeover washes and the antichain lower bound -/

/-- Number of effective (passing validated wet) washes in a schedule, counted on every run's
    `cleaningBefore`, including slot 0. A wash before the first run of a line is startup
    sanitation, not an inter-run changeover; it is counted because it is executed, but from a
    clean start (`emptyLineState`) it clears nothing, so an optimal schedule never spends one
    there. The Dilworth bounds hold for this count, which is at least the changeover count. -/
def changeoverWashCount : List ProductionRun → Nat
  | [] => 0
  | r :: rest => (if isEffectiveWash r.cleaningBefore then 1 else 0) + changeoverWashCount rest

theorem washCount_filter_split (p : ProductionRun → Bool) :
    ∀ xs : List ProductionRun,
      changeoverWashCount (xs.filter p) + changeoverWashCount (xs.filter (fun x => !p x)) =
        changeoverWashCount xs
  | [] => rfl
  | x :: xs => by
      have ih := washCount_filter_split p xs
      cases hp : p x <;> cases hw : isEffectiveWash x.cleaningBefore <;>
        simp [hp, hw, changeoverWashCount] <;> omega

def Incomparable (s t : List Allergen) : Prop := ¬ SubSet s t ∧ ¬ SubSet t s

/-- Pairwise incomparable allergen sets (equivalently, for indices `i ≠ j`,
    `¬ SubSet K[i] K[j]`). -/
def Antichain (K : List (List Allergen)) : Prop := K.Pairwise Incomparable

def checkIncomparable (s t : List Allergen) : Bool := !checkSubSet s t && !checkSubSet t s

def checkAntichain : List (List Allergen) → Bool
  | [] => true
  | s :: K => K.all (checkIncomparable s) && checkAntichain K

theorem checkIncomparable_iff (s t : List Allergen) :
    checkIncomparable s t = true ↔ Incomparable s t := by
  simp only [checkIncomparable, Incomparable, Bool.and_eq_true, Bool.not_eq_true',
    ← checkSubSet_iff, Bool.not_eq_true]

theorem checkAntichain_sound : ∀ {K : List (List Allergen)}, checkAntichain K = true → Antichain K
  | [], _ => List.Pairwise.nil
  | s :: K, h => by
      simp only [checkAntichain, Bool.and_eq_true, List.all_eq_true] at h
      exact List.Pairwise.cons (fun t ht => (checkIncomparable_iff s t).1 (h.1 t ht))
        (checkAntichain_sound h.2)

/-- Every antichain element is set-equal to the effective direct allergens of some run. -/
def CoversAntichain (runs sched : List ProductionRun) (K : List (List Allergen)) : Prop :=
  ∀ s ∈ K, ∃ r ∈ sched, SetEq s (effectiveDirect runs r)

theorem incomparable_symm {s t : List Allergen} (h : Incomparable s t) : Incomparable t s :=
  ⟨h.2, h.1⟩

theorem pairwise_mem_incomparable :
    ∀ {K : List (List Allergen)}, Antichain K → ∀ {a b}, a ∈ K → b ∈ K → a ≠ b →
      Incomparable a b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: K, hK, a, b, ha, hb, hne => by
      rw [Antichain, List.pairwise_cons] at hK
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hb with rfl | hb'
        · exact absurd rfl hne
        · exact hK.1 b hb'
      · rcases List.mem_cons.1 hb with rfl | hb'
        · exact incomparable_symm (hK.1 a ha')
        · exact pairwise_mem_incomparable hK.2 ha' hb' hne

theorem length_le_filter_succ (P : List Allergen → Bool)
    (hP : ∀ a b, P a = true → P b = true → ¬ Incomparable a b) :
    ∀ {K : List (List Allergen)}, Antichain K → K.length ≤ (K.filter (fun s => !P s)).length + 1
  | [], _ => by simp
  | x :: K, hK => by
      rw [Antichain, List.pairwise_cons] at hK
      cases hx : P x
      · have ih := length_le_filter_succ P hP hK.2
        simp [hx]
        omega
      · have hnone : K.filter (fun s => !P s) = K := by
          rw [List.filter_eq_self]
          intro b hb
          cases hb' : P b
          · rfl
          · exact absurd (hK.1 b hb) (hP x b hx hb')
        simp [hx, hnone]

theorem filter_length_of_none (P : List Allergen → Bool) (K : List (List Allergen))
    (h : ∀ s ∈ K, P s = false) : (K.filter (fun s => !P s)).length = K.length := by
  rw [List.filter_eq_self.2]
  intro s hs
  simp [h s hs]

def optLen {α : Type} : Option α → Nat
  | some _ => 1
  | none => 0

theorem afterRun_residue_super (runs : List ProductionRun) (st : LineState) (r : ProductionRun) :
    SubSet st.unmitigatedResidue (afterRun runs st r).unmitigatedResidue := fun _ h =>
  List.mem_append_left _ h

theorem afterRun_residue_eff (runs : List ProductionRun) (st : LineState) (r : ProductionRun) :
    SubSet (effectiveDirect runs r) (afterRun runs st r).unmitigatedResidue := fun _ h =>
  List.mem_append_right _ h

/-- Generalized bound: `o` is at most one antichain element already produced in the current
    wash-free segment (so it is contained in the residue). -/
theorem antichain_bound_aux (runs : List ProductionRun) :
    ∀ (sched : List ProductionRun) (st : LineState) (o : Option (List Allergen))
      (K : List (List Allergen)),
      checkLineFrom runs st sched = true →
      (∀ s, o = some s → SubSet s st.unmitigatedResidue) →
      Antichain K →
      (∀ s, o = some s → ∀ t ∈ K, Incomparable s t) →
      CoversAntichain runs sched K →
      optLen o + K.length ≤ changeoverWashCount sched + 1 := by
  intro sched
  induction sched with
  | nil =>
      intro st o K _ _ _ _ hcov
      cases K with
      | nil => cases o <;> simp [optLen, changeoverWashCount]
      | cons s _ =>
          obtain ⟨r, hr, _⟩ := hcov s (List.mem_cons_self ..)
          cases hr
  | cons r rest ih =>
      intro st o K hline ho hK hoK hcov
      simp only [checkLineFrom, Bool.and_eq_true] at hline
      obtain ⟨hc, hrest⟩ := hline
      have hRC := (checkRunCompliant_iff runs _ r).1 hc
      let E := effectiveDirect runs r
      let st1 := stepCleaning st r.cleaningBefore
      let P : List Allergen → Bool := fun s => checkSetEq s E
      have hP : ∀ a b, P a = true → P b = true → ¬ Incomparable a b := by
        intro a b ha hb hinc
        have ha' := (checkSetEq_iff a E).1 ha
        have hb' := (checkSetEq_iff b E).1 hb
        exact hinc.1 (setSubset_trans ha'.1 hb'.2)
      let K' := K.filter (fun s => !P s)
      have hK' : Antichain K' := List.Pairwise.sublist List.filter_sublist hK
      have hcov' : CoversAntichain runs rest K' := by
        intro t ht
        rw [List.mem_filter] at ht
        obtain ⟨r2, hr2, heq⟩ := hcov t ht.1
        rcases List.mem_cons.1 hr2 with rfl | hr2'
        · have : P t = true := (checkSetEq_iff t _).2 heq
          simp [this] at ht
        · exact ⟨r2, hr2', heq⟩
      have hlenK : K.length ≤ K'.length + 1 := length_le_filter_succ P hP hK
      have hwc1 : isEffectiveWash r.cleaningBefore = true →
          changeoverWashCount (r :: rest) = 1 + changeoverWashCount rest := by
        intro h; simp [changeoverWashCount, h]
      have hwc0 : isEffectiveWash r.cleaningBefore = false →
          changeoverWashCount (r :: rest) = changeoverWashCount rest := by
        intro h; simp [changeoverWashCount, h]
      by_cases hany : ∃ s0 ∈ K, P s0 = true
      · -- Some antichain element is produced by `r`: carry `E` forward.
        obtain ⟨s0, hs0, hPs0⟩ := hany
        have hs0E := (checkSetEq_iff s0 E).1 hPs0
        have hIH := ih (afterRun runs st1 r) (some E) K' hrest
          (by intro s hs; cases hs; exact afterRun_residue_eff runs st1 r)
          hK'
          (by
            intro s hs t ht
            cases hs
            rw [List.mem_filter] at ht
            have hne : s0 ≠ t := by
              intro h; subst h; simp [hPs0] at ht
            have hinc := pairwise_mem_incomparable hK hs0 ht.1 hne
            exact ⟨fun h => hinc.1 (setSubset_trans hs0E.1 h),
                   fun h => hinc.2 (setSubset_trans h hs0E.2)⟩)
          hcov'
        cases hw : isEffectiveWash r.cleaningBefore
        · -- No wash: the residue survives, so `o` (if any) would sit below `s0`.
          have hst1 : stepCleaning st r.cleaningBefore = st := stepCleaning_of_not_wash st _ hw
          have ho_none : o = none := by
            cases o with
            | none => rfl
            | some s =>
                exfalso
                have hsres := ho s rfl
                have hres : SubSet st.unmitigatedResidue E := by
                  have := hRC.2.2.2.1; rw [hst1] at this; exact this
                have hsub : SubSet s s0 :=
                  setSubset_trans hsres (setSubset_trans hres hs0E.2)
                exact (hoK s rfl s0 hs0).1 hsub
          subst ho_none
          simp only [optLen] at hIH ⊢
          rw [hwc0 hw]
          omega
        · have hoo : optLen o ≤ 1 := by cases o <;> simp [optLen]
          simp only [optLen] at hIH
          rw [hwc1 hw]
          omega
      · -- `r` produces no antichain element.
        have hnone : ∀ s ∈ K, P s = false := by
          intro s hs
          cases h : P s
          · rfl
          · exact absurd ⟨s, hs, h⟩ hany
        have hlenEq : K'.length = K.length := filter_length_of_none P K hnone
        cases hw : isEffectiveWash r.cleaningBefore
        · have hst1 : stepCleaning st r.cleaningBefore = st := stepCleaning_of_not_wash st _ hw
          have hIH := ih (afterRun runs st1 r) o K' hrest
            (by
              intro s hs
              have := ho s hs
              rw [← hst1] at this
              exact setSubset_trans this (afterRun_residue_super runs st1 r))
            hK'
            (by
              intro s hs t ht
              rw [List.mem_filter] at ht
              exact hoK s hs t ht.1)
            hcov'
          rw [hwc0 hw]
          omega
        · have hIH := ih (afterRun runs st1 r) none K' hrest
            (by intro s hs; cases hs) hK' (by intro s hs; cases hs) hcov'
          have hoo : optLen o ≤ 1 := by cases o <;> simp [optLen]
          simp only [optLen] at hIH
          rw [hwc1 hw]
          omega

/-- **Dilworth antichain lower bound.** On any safe single-line schedule (any order, from any
    starting state) that produces every set of a pairwise-incomparable antichain `K`, the number
    of effective changeover washes is at least `K.length - 1`. -/
theorem antichain_wash_lower_bound (runs sched : List ProductionRun) (st : LineState)
    (K : List (List Allergen)) (hsafe : checkLineFrom runs st sched = true)
    (hK : Antichain K) (hcov : CoversAntichain runs sched K) :
    K.length - 1 ≤ changeoverWashCount sched := by
  have := antichain_bound_aux runs sched st none K hsafe (by intro s hs; cases hs) hK
    (by intro s hs; cases hs) hcov
  simp only [optLen] at this
  omega

/-- Prefix of a safe line simulation leaves a safe suffix from some state. -/
theorem checkLineFrom_append (runs : List ProductionRun) :
    ∀ (xs ys : List ProductionRun) (st : LineState),
      checkLineFrom runs st (xs ++ ys) = true → ∃ st', checkLineFrom runs st' ys = true := by
  intro xs
  induction xs with
  | nil => intro ys st h; exact ⟨st, h⟩
  | cons x xs ih =>
      intro ys st h
      simp only [List.cons_append, checkLineFrom, Bool.and_eq_true] at h
      exact ih ys _ h.2

theorem residue_persists (runs : List ProductionRun) (A : List Allergen) (r2 : ProductionRun)
    (post : List ProductionRun) (hw2 : isEffectiveWash r2.cleaningBefore = false) :
    ∀ (mid : List ProductionRun) (st : LineState), SubSet A st.unmitigatedResidue →
      (∀ m ∈ mid, isEffectiveWash m.cleaningBefore = false) →
      checkLineFrom runs st (mid ++ r2 :: post) = true →
      SubSet A (effectiveDirect runs r2) := by
  intro mid
  induction mid with
  | nil =>
      intro st hA _ h
      simp only [List.nil_append, checkLineFrom, Bool.and_eq_true] at h
      have hRC := (checkRunCompliant_iff runs _ r2).1 h.1
      rw [stepCleaning_of_not_wash st _ hw2] at hRC
      exact setSubset_trans hA hRC.2.2.2.1
  | cons m mid ih =>
      intro st hA hmid h
      simp only [List.cons_append, checkLineFrom, Bool.and_eq_true] at h
      have hm := hmid m (List.mem_cons_self ..)
      rw [stepCleaning_of_not_wash st _ hm] at h
      exact ih _ (setSubset_trans hA (afterRun_residue_super runs st m))
        (fun x hx => hmid x (List.mem_cons_of_mem _ hx)) h.2

/-- Between two runs on one line with no effective wash in between (and none right before the
    later run), the earlier run's effective direct allergens stay unmitigated, so they must be a
    subset of the later run's effective direct allergens. -/
theorem no_wash_between_implies_subset (runs : List ProductionRun) (st : LineState)
    (pre mid post : List ProductionRun) (r1 r2 : ProductionRun)
    (hsafe : checkLineFrom runs st (pre ++ r1 :: (mid ++ r2 :: post)) = true)
    (hmid : ∀ m ∈ mid, isEffectiveWash m.cleaningBefore = false)
    (hw2 : isEffectiveWash r2.cleaningBefore = false) :
    SubSet (effectiveDirect runs r1) (effectiveDirect runs r2) := by
  obtain ⟨st', h⟩ := checkLineFrom_append runs pre _ st hsafe
  simp only [checkLineFrom, Bool.and_eq_true] at h
  exact residue_persists runs _ r2 post hw2 mid _ (afterRun_residue_eff runs _ r1) hmid h.2

/-- Antichain-aware evaluation with a wash budget. `.infeasible` is returned only for valid
    inputs, a checked antichain whose sets are all produced by the catalog `runs`, and
    `maxWashes + 1 < K.length`. -/
def checkAntichainCovered (runs : List ProductionRun) (K : List (List Allergen)) : Bool :=
  K.all (fun s => runs.any (fun r => checkSetEq s (effectiveDirect runs r)))

theorem checkAntichainCovered_sound {runs : List ProductionRun} {K : List (List Allergen)}
    (h : checkAntichainCovered runs K = true) : CoversAntichain runs runs K := by
  intro s hs
  simp only [checkAntichainCovered, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨r, hr, he⟩ := h s hs
  exact ⟨r, hr, (checkSetEq_iff _ _).1 he⟩

/-- All runs on one line. -/
def SingleLine (runs : List ProductionRun) : Prop :=
  ∃ ln : String, ∀ r ∈ runs, r.line = ln

def checkSingleLine (runs : List ProductionRun) : Bool :=
  match runs with
  | [] => true
  | r :: rest => rest.all (·.line == r.line)

theorem checkSingleLine_iff_SingleLine (runs : List ProductionRun) :
    checkSingleLine runs = true ↔ SingleLine runs := by
  cases runs with
  | nil =>
      constructor
      · intro _; exact ⟨"", by simp⟩
      · intro _; rfl
  | cons r rest =>
      simp only [checkSingleLine, SingleLine, List.all_eq_true, beq_iff_eq, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · intro h; exact ⟨r.line, rfl, h⟩
      · rintro ⟨ln, h1, h2⟩ x hx
        rw [h2 x hx, h1]

/-- On a single-line schedule the line's runs are the whole schedule. -/
theorem lineRuns_singleLine {runs : List ProductionRun} {r : ProductionRun}
    (hs : SingleLine runs) (hr : r ∈ runs) : lineRuns runs r.line = runs := by
  obtain ⟨ln, h⟩ := hs
  unfold lineRuns
  rw [List.filter_eq_self]
  intro x hx
  simp [h x hx, h r hr]

/-- A safe single-line schedule simulates safely from the clean start. -/
theorem singleLine_safe_checkLineFrom {sched : List ProductionRun}
    (hsafe : checkScheduleSafe sched = true) (hs : SingleLine sched) :
    checkLineFrom sched emptyLineState sched = true := by
  cases sched with
  | nil => rfl
  | cons r rest =>
      have hr : r ∈ r :: rest := List.mem_cons_self ..
      simp only [checkScheduleSafe, Bool.and_eq_true, List.all_eq_true] at hsafe
      have := hsafe.2 r hr
      rw [lineRuns_singleLine hs hr] at this
      exact this

/-- Antichain-aware evaluation with a wash budget. `.invalid` for invalid inputs, a multi-line
    schedule (P9-03) or a `K` that is not an antichain (P9-G03); `.infeasible` only for a
    checked antichain whose sets are all produced by the catalog `runs` and
    `maxWashes + 1 < K.length`. -/
def evaluateScheduleWithAntichain (maxWashes : Nat) (runs : List ProductionRun)
    (K : List (List Allergen)) : AllergenVerdict :=
  if !checkScheduleInputsValid runs || !checkSingleLine runs || !checkAntichain K then
    .invalid
  else if checkAntichainCovered runs K && decide (maxWashes + 1 < K.length) then
    .infeasible
  else if checkScheduleSafe runs && decide (changeoverWashCount runs ≤ maxWashes) then
    .verified
  else
    .indeterminate

theorem evaluateScheduleWithAntichain_infeasible_sound {maxWashes : Nat}
    {runs : List ProductionRun} {K : List (List Allergen)}
    (h : evaluateScheduleWithAntichain maxWashes runs K = .infeasible) :
    SingleLine runs ∧ Antichain K ∧ CoversAntichain runs runs K ∧ maxWashes + 1 < K.length ∧
    (∀ (ctx sched : List ProductionRun) (st : LineState),
      checkLineFrom ctx st sched = true → CoversAntichain ctx sched K →
      maxWashes < changeoverWashCount sched) ∧
    (∀ sched : List ProductionRun, checkScheduleSafe sched = true → SingleLine sched →
      CoversAntichain sched sched K → maxWashes < changeoverWashCount sched) := by
  unfold evaluateScheduleWithAntichain at h
  cases h1 : checkScheduleInputsValid runs <;> cases h1' : checkSingleLine runs <;>
  cases h1'' : checkAntichain K <;>
  cases h2 : (checkAntichainCovered runs K && decide (maxWashes + 1 < K.length)) <;>
  cases h3 : (checkScheduleSafe runs && decide (changeoverWashCount runs ≤ maxWashes)) <;>
    simp only [h1, h1', h1'', h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.or_false, Bool.false_or, Bool.or_self, ↓reduceIte, reduceCtorEq] at h
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hK := checkAntichain_sound h1''
    have hgen : ∀ (ctx sched : List ProductionRun) (st : LineState),
        checkLineFrom ctx st sched = true → CoversAntichain ctx sched K →
        maxWashes < changeoverWashCount sched := by
      intro ctx sched st hs hc
      have := antichain_wash_lower_bound ctx sched st K hs hK hc
      omega
    refine ⟨(checkSingleLine_iff_SingleLine runs).1 h1', hK, checkAntichainCovered_sound h2.1,
      h2.2, hgen, ?_⟩
    intro sched hsafe hs hc
    exact hgen sched sched emptyLineState (singleLine_safe_checkLineFrom hsafe hs) hc

/-- `.infeasible` excludes the catalog schedule itself being safe within the budget. -/
theorem evaluateScheduleWithAntichain_infeasible_not_safe {maxWashes : Nat}
    {runs : List ProductionRun} {K : List (List Allergen)}
    (h : evaluateScheduleWithAntichain maxWashes runs K = .infeasible) :
    ¬ (checkScheduleSafe runs = true ∧ changeoverWashCount runs ≤ maxWashes) := by
  obtain ⟨hs, _, hc, _, _, hall⟩ := evaluateScheduleWithAntichain_infeasible_sound h
  rintro ⟨hsafe, hle⟩
  have := hall runs hsafe hs hc
  omega

theorem evaluateScheduleWithAntichain_verified_sound {maxWashes : Nat}
    {runs : List ProductionRun} {K : List (List Allergen)}
    (h : evaluateScheduleWithAntichain maxWashes runs K = .verified) :
    ScheduleSafe runs ∧ changeoverWashCount runs ≤ maxWashes := by
  unfold evaluateScheduleWithAntichain at h
  cases h1 : checkScheduleInputsValid runs <;> cases h1' : checkSingleLine runs <;>
  cases h1'' : checkAntichain K <;>
  cases h2 : (checkAntichainCovered runs K && decide (maxWashes + 1 < K.length)) <;>
  cases h3 : (checkScheduleSafe runs && decide (changeoverWashCount runs ≤ maxWashes)) <;>
    simp only [h1, h1', h1'', h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.or_false, Bool.false_or, Bool.or_self, ↓reduceIte, reduceCtorEq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨(checkScheduleSafe_iff runs).1 h3.1, h3.2⟩

/-- `.infeasible` and a safe within-budget reading of the same runs are mutually exclusive. -/
theorem evaluateScheduleWithAntichain_infeasible_ne_verified (maxWashes : Nat)
    (runs : List ProductionRun) (K : List (List Allergen)) :
    ¬ (evaluateScheduleWithAntichain maxWashes runs K = .infeasible ∧
       ScheduleSafe runs ∧ changeoverWashCount runs ≤ maxWashes) := by
  rintro ⟨h, hs, hle⟩
  exact evaluateScheduleWithAntichain_infeasible_not_safe h
    ⟨(checkScheduleSafe_iff runs).2 hs, hle⟩

theorem filter_len_split {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: l => by
      have ih := filter_len_split p l
      cases hp : p x <;> simp [hp] <;> omega

theorem antichain_lines_aux (ctx sched : List ProductionRun) (st : LineState) :
    ∀ (lines : List String) (K : List (List Allergen)), Antichain K →
      (∀ ln ∈ lines, checkLineFrom ctx st (lineRuns sched ln) = true) →
      (∀ s ∈ K, ∃ r ∈ sched, r.line ∈ lines ∧ SetEq s (effectiveDirect ctx r)) →
      K.length ≤ (lines.map (fun ln => changeoverWashCount (lineRuns sched ln))).sum +
        lines.length
  | [], K, _, _, hcov => by
      cases K with
      | nil => simp
      | cons s _ =>
          obtain ⟨r, _, hl, _⟩ := hcov s (List.mem_cons_self ..)
          cases hl
  | ln :: ls, K, hK, hl, hcov => by
      let P : List Allergen → Bool :=
        fun s => (lineRuns sched ln).any (fun r => checkSetEq s (effectiveDirect ctx r))
      have hsplit := filter_len_split P K
      have hK1 : Antichain (K.filter P) := List.Pairwise.sublist List.filter_sublist hK
      have hK2 : Antichain (K.filter (fun s => !P s)) :=
        List.Pairwise.sublist List.filter_sublist hK
      have hcov1 : CoversAntichain ctx (lineRuns sched ln) (K.filter P) := by
        intro s hs
        rw [List.mem_filter] at hs
        have := hs.2
        simp only [P, List.any_eq_true] at this
        obtain ⟨r, hr, he⟩ := this
        exact ⟨r, hr, (checkSetEq_iff _ _).1 he⟩
      have hb1 := antichain_wash_lower_bound ctx (lineRuns sched ln) st (K.filter P)
        (hl ln (List.mem_cons_self ..)) hK1 hcov1
      have hb2 := antichain_lines_aux ctx sched st ls (K.filter (fun s => !P s)) hK2
        (fun l hl' => hl l (List.mem_cons_of_mem _ hl'))
        (by
          intro s hs
          rw [List.mem_filter] at hs
          obtain ⟨r, hr, hrl, he⟩ := hcov s hs.1
          refine ⟨r, hr, ?_, he⟩
          rcases List.mem_cons.1 hrl with h | h
          · exfalso
            have hP : P s = true := by
              simp only [P, List.any_eq_true]
              refine ⟨r, ?_, (checkSetEq_iff _ _).2 he⟩
              unfold lineRuns
              rw [List.mem_filter]
              exact ⟨hr, by simp [h]⟩
            simp [hP] at hs
          · exact h)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem washCount_lines_le :
    ∀ (lines : List String) (xs : List ProductionRun), lines.Nodup →
      (lines.map (fun ln => changeoverWashCount (lineRuns xs ln))).sum ≤ changeoverWashCount xs
  | [], _, _ => by simp
  | ln :: ls, xs, hnd => by
      rw [List.nodup_cons] at hnd
      have hsplit := washCount_filter_split (fun r => r.line == ln) xs
      have hrest : ∀ l ∈ ls, changeoverWashCount (lineRuns xs l) =
          changeoverWashCount (lineRuns (xs.filter (fun r => !(r.line == ln))) l) := by
        intro l hl
        have hne : l ≠ ln := fun h => hnd.1 (h ▸ hl)
        unfold lineRuns
        rw [List.filter_filter]
        congr 1
        apply List.filter_congr
        intro r _
        by_cases h : r.line = l
        · simp [h, hne]
        · simp [h]
      have ih := washCount_lines_le ls (xs.filter (fun r => !(r.line == ln))) hnd.2
      rw [List.map_cons, List.sum_cons, List.map_congr_left hrest]
      unfold lineRuns
      unfold lineRuns at ih
      omega

/-- **Multi-line antichain lower bound (P9-03).** A safe schedule spread over a list of
    distinct lines that produces every set of an antichain `K` needs at least
    `K.length - lines.length` effective washes in total. -/
theorem multiline_antichain_wash_lower_bound (sched : List ProductionRun) (lines : List String)
    (K : List (List Allergen)) (hnd : lines.Nodup) (hlines : ∀ r ∈ sched, r.line ∈ lines)
    (hsafe : checkScheduleSafe sched = true) (hK : Antichain K)
    (hcov : CoversAntichain sched sched K) :
    K.length ≤ changeoverWashCount sched + lines.length := by
  have hl : ∀ ln ∈ lines, checkLineFrom sched emptyLineState (lineRuns sched ln) = true := by
    intro ln _
    cases h : lineRuns sched ln with
    | nil => rfl
    | cons r rest =>
        have hr : r ∈ lineRuns sched ln := by rw [h]; exact List.mem_cons_self ..
        unfold lineRuns at hr
        rw [List.mem_filter] at hr
        have hln : r.line = ln := by simpa using hr.2
        simp only [checkScheduleSafe, Bool.and_eq_true, List.all_eq_true] at hsafe
        have := hsafe.2 r hr.1
        rw [hln, h] at this
        exact this
  have h1 := antichain_lines_aux sched sched emptyLineState lines K hK hl
    (by
      intro s hs
      obtain ⟨r, hr, he⟩ := hcov s hs
      exact ⟨r, hr, hlines r hr, he⟩)
  have h2 := washCount_lines_le lines sched hnd
  omega

/-! ## Multi-shift chaining, catalog coverage -/

/-- Line state after simulating `xs` from `st0` (end of a shift). -/
def finalLineState (runs : List ProductionRun) : LineState → List ProductionRun → LineState
  | st, [] => st
  | st, r :: rest => finalLineState runs (afterRun runs (stepCleaning st r.cleaningBefore) r) rest

/-- Checking a concatenated line run is checking the first shift, then the second from the
    first shift's final state. -/
theorem line_concat_iff_continue (runs : List ProductionRun) (st0 : LineState)
    (xs ys : List ProductionRun) :
    checkLineFrom runs st0 (xs ++ ys) = true ↔
      checkLineFrom runs st0 xs = true ∧
      checkLineFrom runs (finalLineState runs st0 xs) ys = true := by
  induction xs generalizing st0 with
  | nil => simp [checkLineFrom, finalLineState]
  | cons x xs ih =>
      simp only [List.cons_append, checkLineFrom, finalLineState, Bool.and_eq_true, ih, and_assoc]

/-- Single-line check from an explicit starting state. -/
def checkSingleLineFrom (runs : List ProductionRun) (st0 : LineState)
    (xs : List ProductionRun) : Bool :=
  checkSingleLine xs && checkLineFrom runs st0 xs

/-- Evaluate one line of a schedule from an explicit starting state (e.g. the previous shift's
    `finalLineState`) instead of the clean-start premise. -/
def evaluateLineScheduleFrom (runs : List ProductionRun) (st0 : LineState) (ln : String) :
    AllergenVerdict :=
  if !checkScheduleInputsValid runs then .invalid
  else if checkLineFrom runs st0 (lineRuns runs ln) then .verified
  else .indeterminate

/-- SPEC name for the chained evaluator. -/
abbrev evaluateScheduleFrom := evaluateLineScheduleFrom

theorem evaluateLineScheduleFrom_verified_sound {runs : List ProductionRun} {st0 : LineState}
    {ln : String} (h : evaluateLineScheduleFrom runs st0 ln = .verified) :
    checkScheduleInputsValid runs = true ∧ LineSafe runs st0 (lineRuns runs ln) := by
  unfold evaluateLineScheduleFrom at h
  cases h1 : checkScheduleInputsValid runs <;>
  cases h2 : checkLineFrom runs st0 (lineRuns runs ln) <;> simp [h1, h2] at h
  exact ⟨rfl, (checkLineFrom_iff runs _ _).1 h2⟩

/-- Catalog coverage: every catalog SKU is produced by some run. -/
def checkCoversCatalog (catalog : List AllergenSKU) (runs : List ProductionRun) : Bool :=
  catalog.all fun s => runs.any fun r => r.sku == s

theorem checkCoversCatalog_sound {catalog : List AllergenSKU} {runs : List ProductionRun}
    (h : checkCoversCatalog catalog runs = true) : ∀ s ∈ catalog, ∃ r ∈ runs, r.sku = s := by
  intro s hs
  simp only [checkCoversCatalog, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact h s hs

/-- The empty schedule is safe (the list-induction base case); require `checkCoversCatalog`
    when a schedule must actually produce the catalog. -/
theorem checkScheduleSafe_nil : checkScheduleSafe [] = true := rfl

/-! ## The 9-bit category collapse -/

/-- A naive category-level mask (one bit per major category). -/
def nineBitCategoryMask (xs : List Allergen) : List AllergenCategory := xs.map Allergen.category

/-- A naive 9-bit line checker: category residue must be within the run's category mask, and the
    label is checked by category only. -/
def checkNineBitLineFrom : List AllergenCategory → List ProductionRun → Bool
  | _, [] => true
  | res, r :: rest =>
      let cats := nineBitCategoryMask (directOf r)
      let res1 := match r.cleaningBefore with
        | .validatedWetWash cleared true =>
            res.filter (fun c => !decide (c ∈ nineBitCategoryMask cleared))
        | _ => res
      res1.all (fun c => decide (c ∈ cats)) &&
      cats.all (fun c => decide (c ∈ nineBitCategoryMask r.declaredLabel)) &&
      checkNineBitLineFrom (res1 ++ cats) rest

theorem nineBit_collapses_species :
    nineBitCategoryMask [.treeNut .walnut] = nineBitCategoryMask [.treeNut .almond] := rfl

/-- Generic two-run separation (hand-built SKUs; the CSV benchmark version is
    `B2_nineBit_false_zero_wash_separation` in the generated Phase 9 module): walnut then
    almond on one line with no wash passes the 9-bit checker at zero washes, but the
    species-level engine rejects it. -/
def walnutDemoSku : AllergenSKU := ⟨"W", "walnut_demo", .declared [.treeNut .walnut] [], [], []⟩
def almondDemoSku : AllergenSKU := ⟨"A", "almond_demo", .declared [.treeNut .almond] [], [], []⟩

def nineBitDemo : List ProductionRun :=
  [⟨0, "Line_A", 0, walnutDemoSku, [.treeNut .walnut], [], .none, [], 0⟩,
   ⟨1, "Line_A", 1, almondDemoSku, [.treeNut .almond], [], .none, [], 0⟩]

theorem nineBit_false_zero_wash_separation :
    checkNineBitLineFrom [] nineBitDemo = true ∧ changeoverWashCount nineBitDemo = 0 ∧
    evaluateSchedule nineBitDemo = .indeterminate := by
  decide +kernel

/-! ## Tier 1 / Tier 2 wrappers -/

/-- Name with leading and trailing ASCII `Char.isWhitespace` removed, as a character list
    (kernel-reducible; consistent with Phases 6–8.1). -/
def allergenTrimName (n : String) : List Char :=
  ((n.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

def allergenNameOk (n : String) : Bool :=
  !(allergenTrimName n).isEmpty && decide (allergenTrimName n = n.toList)

/-- Non-blank, already-trimmed SKU ids and names; equal ids or equal names mean the same SKU. -/
def checkAllergenNamesTrimmedDistinct (runs : List ProductionRun) : Bool :=
  runs.all (fun r => allergenNameOk r.sku.id && allergenNameOk r.sku.name) &&
  runs.all (fun r => runs.all (fun r' =>
    (!decide (r.sku.id = r'.sku.id) || decide (r.sku = r'.sku)) &&
    (!decide (r.sku.name = r'.sku.name) || decide (r.sku = r'.sku))))

def designatedLines : List String := ["Line_A", "Line_B"]

def checkDesignatedLines (runs : List ProductionRun) : Bool :=
  runs.all (fun r => decide (r.line ∈ designatedLines))

def checkNoUnknownProfiles (runs : List ProductionRun) : Bool :=
  runs.all (fun r => decide (r.sku.profile ≠ .unknown))

def checkDesignatedInputs (runs : List ProductionRun) : Bool :=
  checkDesignatedLines runs && checkAllergenNamesTrimmedDistinct runs &&
  checkNoUnknownProfiles runs && checkScheduleInputsValid runs

/-- Conservative internal plant policy (P9-05, stricter than 21 CFR § 117.135): `Line_B` is
    the dedicated major-allergen-free line, so no run on it has effective direct or supplier
    cross-contact allergens, whether or not the run is marked `.dedicatedLine`. This is modeled
    schedule dedication only; independently validated physical facility segregation (separate
    equipment, air handling, traffic and utensils) is a trusted premise outside the model. -/
def checkLineBAllergenFree (runs : List ProductionRun) : Bool :=
  runs.all fun r => !(r.line == "Line_B") ||
    (effectiveDirect runs r == [] && effectiveSupplierCC runs r == [])

theorem checkLineBAllergenFree_sound {runs : List ProductionRun}
    (h : checkLineBAllergenFree runs = true) :
    ∀ r ∈ runs, r.line = "Line_B" →
      effectiveDirect runs r = [] ∧ effectiveSupplierCC runs r = [] := by
  intro r hr hl
  simp only [checkLineBAllergenFree, List.all_eq_true] at h
  have := h r hr
  simpa [hl] using this

def checkDesignatedPlantSchedule (runs : List ProductionRun) : Bool :=
  checkDesignatedInputs runs && checkStrictDedicatedSafe runs && checkLineBAllergenFree runs

def evaluateDesignatedPlantSchedule (runs : List ProductionRun) : AllergenVerdict :=
  if !checkDesignatedInputs runs then .invalid
  else if checkStrictDedicatedSafe runs && checkLineBAllergenFree runs then .verified
  else .indeterminate

theorem checkDesignatedPlantSchedule_sound {runs : List ProductionRun}
    (h : checkDesignatedPlantSchedule runs = true) :
    ScheduleSafe runs ∧ (∀ r ∈ runs, r.line ∈ designatedLines) ∧
    (∀ r ∈ runs, r.sku.profile ≠ .unknown) ∧ StrictDedicatedSafe runs ∧
    (∀ r ∈ runs, r.line = "Line_B" →
      effectiveDirect runs r = [] ∧ effectiveSupplierCC runs r = []) := by
  simp only [checkDesignatedPlantSchedule, Bool.and_eq_true] at h
  have hsd := checkStrictDedicatedSafe_sound h.1.2
  have hin := h.1.1
  simp only [checkDesignatedInputs, checkDesignatedLines, checkNoUnknownProfiles,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hin
  exact ⟨hsd.1, hin.1.1.1, hin.1.2, hsd, checkLineBAllergenFree_sound h.2⟩

theorem evaluateDesignatedPlantSchedule_sound {runs : List ProductionRun}
    (h : evaluateDesignatedPlantSchedule runs = .verified) :
    checkDesignatedPlantSchedule runs = true := by
  unfold evaluateDesignatedPlantSchedule at h
  unfold checkDesignatedPlantSchedule
  cases h1 : checkDesignatedInputs runs <;>
  cases h2 : (checkStrictDedicatedSafe runs && checkLineBAllergenFree runs) <;>
    simp_all

theorem evaluateDesignatedPlantSchedule_verified_sound {runs : List ProductionRun}
    (h : evaluateDesignatedPlantSchedule runs = .verified) :
    ScheduleSafe runs ∧ (∀ r ∈ runs, r.line ∈ designatedLines) ∧
    (∀ r ∈ runs, r.sku.profile ≠ .unknown) ∧ StrictDedicatedSafe runs ∧
    (∀ r ∈ runs, r.line = "Line_B" →
      effectiveDirect runs r = [] ∧ effectiveSupplierCC runs r = []) :=
  checkDesignatedPlantSchedule_sound (evaluateDesignatedPlantSchedule_sound h)

end RobustFormulation.AllergenGraph
