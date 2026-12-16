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

Trusted, not proved (outside the kernel): the analytical swab LOD and swab-site selection,
supplier allergen COA honesty, shop-floor adherence to validated sanitation SOPs, clinical
eliciting doses (ED01 / ED05), and non-U.S. allergen lists (EU-14, sulfites, gluten).
Benchmark data in `data/allergen_skus.csv` are synthetic specifications.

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

/-- Equipment line state: residue not yet mitigated, allergens washed to below LOD (history is
    never erased), and whether an `.unknown` lot ever ran. -/
structure LineState where
  unmitigatedResidue : List Allergen
  belowLODHistory : List Allergen
  exposedUnknown : Bool
  deriving Repr, DecidableEq

def emptyLineState : LineState := ⟨[], [], false⟩

/-- Effect of a changeover action. Dry brushing, a failed swab, `.none` and `.dedicatedLine`
    clear nothing; a passing validated wet wash moves the cleared allergens from
    `unmitigatedResidue` into `belowLODHistory` (below LOD, not absent). -/
def stepCleaning (st : LineState) : CleaningAction → LineState
  | .validatedWetWash cleared true =>
      { st with
        unmitigatedResidue := setDiff st.unmitigatedResidue cleared
        belowLODHistory :=
          setUnion st.belowLODHistory
            (st.unmitigatedResidue.filter (fun a => decide (a ∈ cleared))) }
  | _ => st

theorem stepCleaning_of_not_wash (st : LineState) (act : CleaningAction)
    (h : isEffectiveWash act = false) : stepCleaning st act = st := by
  cases act with
  | validatedWetWash c b => cases b <;> simp_all [isEffectiveWash, stepCleaning]
  | _ => rfl

theorem dryBrush_preserves_residue (st : LineState) : stepCleaning st .dryBrush = st := rfl

theorem failed_swab_preserves_residue (st : LineState) (cleared : List Allergen) :
    stepCleaning st (.validatedWetWash cleared false) = st := rfl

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

/-- `(iv)` of SPEC §13.1: distinct run ids and every rework parent resolves to a run of strictly
    smaller topological rank (which makes the rework relation acyclic). -/
def ReworkGraphValid (runs : List ProductionRun) : Prop :=
  (runs.map (·.runId)).Nodup ∧
  ∀ r ∈ runs, ∀ pid ∈ r.reworkParents,
    ∃ p, lookupRun runs pid = some p ∧ p.topoRank < r.topoRank

def parentOk (runs : List ProductionRun) (r : ProductionRun) (pid : Nat) : Bool :=
  match lookupRun runs pid with
  | some p => decide (p.topoRank < r.topoRank)
  | none => false

def checkReworkGraphValid (runs : List ProductionRun) : Bool :=
  decide ((runs.map (·.runId)).Nodup) && runs.all (fun r => r.reworkParents.all (parentOk runs r))

theorem parentOk_iff (runs : List ProductionRun) (r : ProductionRun) (pid : Nat) :
    parentOk runs r pid = true ↔ ∃ p, lookupRun runs pid = some p ∧ p.topoRank < r.topoRank := by
  unfold parentOk
  cases lookupRun runs pid <;> simp

theorem checkReworkGraphValid_iff (runs : List ProductionRun) :
    checkReworkGraphValid runs = true ↔ ReworkGraphValid runs := by
  simp only [checkReworkGraphValid, ReworkGraphValid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, parentOk_iff]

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
      obtain ⟨p, hp, _⟩ := hv.2 _ hr _ hpid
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
      obtain ⟨p', hp', hlt⟩ := hv.2 _ hr' _ hpid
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

/-- `RunCompliant runs st r`, where `st` is the line state after the changeover action (just
    before the run):
    (v) no `.unknown` ancestry and no unknown exposure on the line;
    (ii) every effective direct allergen is on the label (21 CFR § 117.135(c)(2)(ii));
    (i) all unmitigated residue is among the run's own effective direct allergens
        (21 CFR § 117.135(c)(2)(i)), independent of `palDeclared`;
    (iii) free-from claims are disjoint from effective direct, supplier cross-contact,
        unmitigated residue and below-LOD history. -/
def RunCompliant (runs : List ProductionRun) (st : LineState) (r : ProductionRun) : Prop :=
  effectiveUnknown runs r = false ∧ st.exposedUnknown = false ∧
  SubSet (effectiveDirect runs r) r.declaredLabel ∧
  SubSet st.unmitigatedResidue (effectiveDirect runs r) ∧
  DisjointSet r.sku.freeFromClaims
    (effectiveDirect runs r ++ effectiveSupplierCC runs r ++ st.unmitigatedResidue ++
      st.belowLODHistory)

def checkRunCompliant (runs : List ProductionRun) (st : LineState) (r : ProductionRun) : Bool :=
  !effectiveUnknown runs r && !st.exposedUnknown &&
  checkSubSet (effectiveDirect runs r) r.declaredLabel &&
  checkSubSet st.unmitigatedResidue (effectiveDirect runs r) &&
  checkDisjoint r.sku.freeFromClaims
    (effectiveDirect runs r ++ effectiveSupplierCC runs r ++ st.unmitigatedResidue ++
      st.belowLODHistory)

theorem checkRunCompliant_iff (runs : List ProductionRun) (st : LineState) (r : ProductionRun) :
    checkRunCompliant runs st r = true ↔ RunCompliant runs st r := by
  simp only [checkRunCompliant, RunCompliant, Bool.and_eq_true, Bool.not_eq_true',
    checkSubSet_iff, checkDisjoint_iff, and_assoc]

/-- State after a run: its effective direct allergens join the unmitigated residue. -/
def afterRun (runs : List ProductionRun) (st : LineState) (r : ProductionRun) : LineState :=
  { st with
    unmitigatedResidue := setUnion st.unmitigatedResidue (effectiveDirect runs r)
    exposedUnknown := st.exposedUnknown || effectiveUnknown runs r }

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

/-- Valid inputs: a valid acyclic rework graph, no `.unknown` ancestry anywhere, and strictly
    increasing positions on every line (so list order is line order). -/
def checkScheduleInputsValid (runs : List ProductionRun) : Bool :=
  checkReworkGraphValid runs &&
  runs.all (fun r => !effectiveUnknown runs r) &&
  runs.all (fun r => checkPositionsIncreasing (lineRuns runs r.line))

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
  exact checkReworkGraphValid_sound h1.1.1

/-- Precautionary allergen labeling never changes cross-contact compliance. -/
theorem pal_does_not_excuse_cross_contact (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (pal : List Allergen) :
    checkRunCompliant runs st { r with palDeclared := pal } = checkRunCompliant runs st r := by
  have hd : effectiveDirect runs { r with palDeclared := pal } = effectiveDirect runs r := by
    unfold effectiveDirect closure; rfl
  have hs : effectiveSupplierCC runs { r with palDeclared := pal } = effectiveSupplierCC runs r := by
    unfold effectiveSupplierCC closure; rfl
  have hu : effectiveUnknown runs { r with palDeclared := pal } = effectiveUnknown runs r := by
    unfold effectiveUnknown closure; rfl
  simp only [checkRunCompliant, hd, hs, hu]

/-- Unmitigated cross-contact fails whatever the "may contain" statement says. -/
theorem pal_cannot_cover_residue (runs : List ProductionRun) (st : LineState)
    (r : ProductionRun) (pal : List Allergen)
    (h : ¬ SubSet st.unmitigatedResidue (effectiveDirect runs r)) :
    checkRunCompliant runs st { r with palDeclared := pal } = false := by
  rw [pal_does_not_excuse_cross_contact]
  cases hc : checkRunCompliant runs st r
  · rfl
  · exact absurd ((checkRunCompliant_iff runs st r).1 hc).2.2.2.1 h

/-! ## Strict dedicated-line semantics -/

def lineStateBeforeAux (runs : List ProductionRun) (id : Nat) :
    LineState → List ProductionRun → Option LineState
  | _, [] => none
  | st, r :: rest =>
      if r.runId == id then some (stepCleaning st r.cleaningBefore)
      else lineStateBeforeAux runs id (afterRun runs (stepCleaning st r.cleaningBefore) r) rest

/-- Line state just before run `r` (after its changeover action). -/
def runStateBefore (runs : List ProductionRun) (r : ProductionRun) : Option LineState :=
  lineStateBeforeAux runs r.runId emptyLineState (lineRuns runs r.line)

/-- A run is strictly dedicated-free when its line state before it is completely empty: no
    unmitigated residue and no below-LOD history (a washed line is not a dedicated line). -/
def checkRunStrictDedicatedFree (runs : List ProductionRun) (r : ProductionRun) : Bool :=
  match runStateBefore runs r with
  | some st => st.unmitigatedResidue.isEmpty && st.belowLODHistory.isEmpty && !st.exposedUnknown
  | none => false

/-- SPEC §13 name for the per-run strict check. -/
abbrev checkStrictDedicatedFree := checkRunStrictDedicatedFree

def StrictDedicatedSafe (runs : List ProductionRun) : Prop :=
  ScheduleSafe runs ∧
  ∀ r ∈ runs, r.cleaningBefore = .dedicatedLine →
    ∃ st, runStateBefore runs r = some st ∧ st.unmitigatedResidue = [] ∧
      st.belowLODHistory = []

def checkStrictDedicatedSafe (runs : List ProductionRun) : Bool :=
  checkScheduleSafe runs &&
  runs.all (fun r =>
    match r.cleaningBefore with
    | .dedicatedLine => checkRunStrictDedicatedFree runs r
    | _ => true)

theorem checkRunStrictDedicatedFree_sound {runs : List ProductionRun} {r : ProductionRun}
    (h : checkRunStrictDedicatedFree runs r = true) :
    ∃ st, runStateBefore runs r = some st ∧ st.unmitigatedResidue = [] ∧
      st.belowLODHistory = [] := by
  unfold checkRunStrictDedicatedFree at h
  cases hs : runStateBefore runs r with
  | none => rw [hs] at h; cases h
  | some st =>
      rw [hs] at h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact ⟨st, rfl, h.1.1, h.1.2⟩

theorem checkStrictDedicatedSafe_sound {runs : List ProductionRun}
    (h : checkStrictDedicatedSafe runs = true) : StrictDedicatedSafe runs := by
  unfold checkStrictDedicatedSafe at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨(checkScheduleSafe_iff runs).1 h.1, ?_⟩
  intro r hr hd
  have := h.2 r hr
  rw [hd] at this
  exact checkRunStrictDedicatedFree_sound this

/-! ## Changeover washes and the antichain lower bound -/

def changeoverWashCount : List ProductionRun → Nat
  | [] => 0
  | r :: rest => (if isEffectiveWash r.cleaningBefore then 1 else 0) + changeoverWashCount rest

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

def evaluateScheduleWithAntichain (maxWashes : Nat) (runs : List ProductionRun)
    (K : List (List Allergen)) : AllergenVerdict :=
  if !checkScheduleInputsValid runs then .invalid
  else if checkAntichain K && checkAntichainCovered runs K && decide (maxWashes + 1 < K.length)
    then .infeasible
  else if checkScheduleSafe runs && decide (changeoverWashCount runs ≤ maxWashes) then .verified
  else .indeterminate

theorem evaluateScheduleWithAntichain_infeasible_sound {maxWashes : Nat}
    {runs : List ProductionRun} {K : List (List Allergen)}
    (h : evaluateScheduleWithAntichain maxWashes runs K = .infeasible) :
    Antichain K ∧
    ∀ (ctx sched : List ProductionRun) (st : LineState),
      checkLineFrom ctx st sched = true → CoversAntichain ctx sched K →
      maxWashes < changeoverWashCount sched := by
  unfold evaluateScheduleWithAntichain at h
  cases h1 : checkScheduleInputsValid runs <;>
  cases h2 : (checkAntichain K && checkAntichainCovered runs K &&
    decide (maxWashes + 1 < K.length)) <;>
  cases h3 : (checkScheduleSafe runs && decide (changeoverWashCount runs ≤ maxWashes)) <;>
    simp only [h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq] at h
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hK := checkAntichain_sound h2.1.1
    refine ⟨hK, ?_⟩
    intro ctx sched st hs hc
    have := antichain_wash_lower_bound ctx sched st K hs hK hc
    omega

theorem evaluateScheduleWithAntichain_verified_sound {maxWashes : Nat}
    {runs : List ProductionRun} {K : List (List Allergen)}
    (h : evaluateScheduleWithAntichain maxWashes runs K = .verified) :
    ScheduleSafe runs ∧ changeoverWashCount runs ≤ maxWashes := by
  unfold evaluateScheduleWithAntichain at h
  cases h1 : checkScheduleInputsValid runs <;>
  cases h2 : (checkAntichain K && checkAntichainCovered runs K &&
    decide (maxWashes + 1 < K.length)) <;>
  cases h3 : (checkScheduleSafe runs && decide (changeoverWashCount runs ≤ maxWashes)) <;>
    simp only [h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨(checkScheduleSafe_iff runs).1 h3.1, h3.2⟩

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

def checkDesignatedPlantSchedule (runs : List ProductionRun) : Bool :=
  checkDesignatedInputs runs && checkScheduleSafe runs

def evaluateDesignatedPlantSchedule (runs : List ProductionRun) : AllergenVerdict :=
  if !checkDesignatedInputs runs then .invalid
  else if checkScheduleSafe runs then .verified
  else .indeterminate

theorem checkDesignatedPlantSchedule_sound {runs : List ProductionRun}
    (h : checkDesignatedPlantSchedule runs = true) :
    ScheduleSafe runs ∧ (∀ r ∈ runs, r.line ∈ designatedLines) ∧
    (∀ r ∈ runs, r.sku.profile ≠ .unknown) := by
  simp only [checkDesignatedPlantSchedule, checkDesignatedInputs, checkDesignatedLines,
    checkNoUnknownProfiles, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨(checkScheduleSafe_iff runs).1 h.2, h.1.1.1.1, h.1.1.2⟩

theorem evaluateDesignatedPlantSchedule_sound {runs : List ProductionRun}
    (h : evaluateDesignatedPlantSchedule runs = .verified) :
    checkDesignatedPlantSchedule runs = true := by
  unfold evaluateDesignatedPlantSchedule at h
  unfold checkDesignatedPlantSchedule
  cases h1 : checkDesignatedInputs runs <;> cases h2 : checkScheduleSafe runs <;>
    simp_all

theorem evaluateDesignatedPlantSchedule_verified_sound {runs : List ProductionRun}
    (h : evaluateDesignatedPlantSchedule runs = .verified) :
    ScheduleSafe runs ∧ (∀ r ∈ runs, r.line ∈ designatedLines) ∧
    (∀ r ∈ runs, r.sku.profile ≠ .unknown) :=
  checkDesignatedPlantSchedule_sound (evaluateDesignatedPlantSchedule_sound h)

end RobustFormulation.AllergenGraph
