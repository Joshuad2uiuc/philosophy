module

public import Philosophy.Logic.Studies.Deduction

/-!
# Two changes to intuitionistic semantics

Joan Moschovakis, SEP *Intuitionistic Logic*, §6.1, discusses removing
explosion and adding intermediate principles. The changes go in different
directions. Only the first section lets worlds support absurdity.

Compare Hannes Diener and Maarten McKubre-Jordens, *Classifying Material
Implications over Minimal Logic*, Propositions 8–13 and model W4.
We use their abnormal worlds and four-point diamond. We vary valuations
explicitly in the frame results, so individual valuations can omit upsets.
The classical reasoning in the frame proofs is in the metatheory.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Intermediate

open Philosophy.Logic.Persistence Philosophy.Logic.Studies.Deduction
open Form

/-! ## Minimal logic -/

/-- The worlds supporting absurdity form an upward closed set. -/
structure Marking (m : Model) where
  abnormal : m.W → Prop
  spread : ∀ {u v}, m.sees u v → abnormal u → abnormal v

variable {m : Model}

def forces (a : Marking m) : Form → m.W → Prop
  | atom k, w => m.val w k
  | bot, w => a.abnormal w
  | conj p q, w => forces a p w ∧ forces a q w
  | disj p q, w => forces a p w ∨ forces a q w
  | imp p q, w => ∀ v, m.sees w v → forces a p v → forces a q v

def clear (m : Model) : Marking m := ⟨fun _ => False, fun _ => id⟩

/-- Removing every mark recovers ordinary forcing for the entire language. -/
theorem clear_iff (p : Form) (w : m.W) : forces (clear m) p w ↔ holds m p w := by
  induction p generalizing w with
  | atom | bot => exact Iff.rfl
  | conj _ _ ih jh => exact and_congr (ih w) (jh w)
  | disj _ _ ih jh => exact or_congr (ih w) (jh w)
  | imp _ _ ih jh =>
    exact ⟨fun h v e hp => (jh v).mp (h v e ((ih v).mpr hp)),
      fun h v e hp => (jh v).mpr (h v e ((ih v).mp hp))⟩

def marked (m : Model) : Marking m := ⟨fun _ => True, fun _ => id⟩

/-- A contradiction yields any negation because the mark persists.
The second conjunct exhibits a clash about atom 0 with no support for
atom 1. Mask 7 means everywhere and 0 means nowhere. -/
theorem negative_explosion :
    (∀ (m : Model) (a : Marking m) (p q : Form) (w : m.W),
      forces a (imp (deny p) (imp p (deny q))) w) ∧
    (let a := marked (sample [7, 0])
     forces a (atom 0) Site.root ∧ forces a (deny (atom 0)) Site.root ∧
       ¬forces a (atom 1) Site.root) := by
  constructor
  · intro m a p q w u _ np v uv pv z vz _
    exact a.spread vz (np v uv pv)
  · exact ⟨rfl, fun _ _ _ => trivial, fun h => Bool.noConfusion h⟩

/-- An implication tests future stages too. With the valuation held fixed,
explosion holds exactly when every accessible abnormal world already
supports all atoms. This need not require an empty marking. -/
theorem explosion_iff (a : Marking m) (w : m.W) :
    (∀ p, forces a (imp bot p) w) ↔
    (∀ v, m.sees w v → a.abnormal v → ∀ k, m.val v k) := by
  constructor
  · exact fun h v e bad k => h (atom k) v e bad
  · intro h p
    induction p with
    | atom k => exact fun v e bad => h v e bad k
    | bot => exact fun _ _ bad => bad
    | conj _ _ ih jh => exact fun v e bad => ⟨ih v e bad, jh v e bad⟩
    | disj _ _ ih _ => exact fun v e bad => Or.inl (ih v e bad)
    | imp _ _ _ jh =>
      exact fun v e bad _ later _ => jh _ (m.trans e later) (a.spread later bad)

theorem forces_persist (a : Marking m) (f : Form) {x y : m.W} (edge : m.sees x y) :
    forces a f x → forces a f y := by
  induction f with
  | atom k => exact m.grows k edge
  | bot => exact a.spread edge
  | conj _ _ ih jh => exact fun h => ⟨ih h.1, jh h.2⟩
  | disj _ _ ih jh => exact Or.imp ih jh
  | imp => exact fun h _ next => h _ (m.trans edge next)

/-- With a decision for p, eliminating its double negation costs exactly
the right to infer p from absurdity. -/
theorem decision_cost (a : Marking m) (p : Form) (w : m.W)
    (dec : forces a (decision p) w) :
    forces a (imp (deny (deny p)) p) w ↔ forces a (imp bot p) w := by
  constructor
  · exact fun h v e bad => h v e (fun _ later _ => a.spread later bad)
  · intro escape v e nn
    cases dec with
    | inl h => exact forces_persist a p e h
    | inr h => exact escape v e (nn v (m.refl v) (forces_persist a (deny p) e h))

/-- Even decisions for every formula fail to give full double negation
elimination. Every negation holds on the marked frame. -/
theorem all_decisions :
    let m := sample [0]
    let a := marked m
    (∀ w p, forces a (decision p) w) ∧
    ¬forces a (imp (deny (deny (atom 0))) (atom 0)) Site.root := by
  intro m a
  have dec : ∀ w p, forces a (decision p) w :=
    fun _ _ => Or.inr (fun _ _ _ => trivial)
  exact ⟨dec, fun h => Bool.noConfusion
    ((decision_cost a _ _ (dec _ _)).mp h _ (m.refl _) trivial)⟩

/-! ## Intermediate logics

Return to ordinary forcing. Fix the accessible stages and replace only
the interpretation of the letters. Both schemata are tested at a point.
-/

structure Assignment (m : Model) where
  val : m.W → Nat → Prop
  grows : ∀ {u v} (k : Nat), m.sees u v → val u k → val v k

def interpret (s : Assignment m) : Model := { m with val := s.val, grows := s.grows }

/-- Make the first letter true above u and the others true above v. -/
def cones (m : Model) (u v : m.W) : Assignment m where
  val w k := m.sees (if k = 0 then u else v) w
  grows := fun _ e h => m.trans h e

def Compares (m : Model) (w : m.W) : Prop :=
  ∀ (s : Assignment m) (p q : Form), holds (interpret s) (disj (imp p q) (imp q p)) w

def Testable (m : Model) (w : m.W) : Prop :=
  ∀ (s : Assignment m) (p : Form), holds (interpret s) (decision (deny p)) w

/-- Gödel–Dummett prelinearity characterizes comparability of futures.
Picking the two principal upsets as letters forces the converse. -/
theorem prelinear_iff (m : Model) (w : m.W) :
    Compares m w ↔ ∀ u v, m.sees w u → m.sees w v → m.sees u v ∨ m.sees v u := by
  constructor
  · intro h u v hu hv
    cases h (cones m u v) (atom 0) (atom 1) with
    | inl f => exact Or.inr (f u hu (m.refl u))
    | inr f => exact Or.inl (f v hv (m.refl v))
  · exact fun line s => linear_futures.1 (interpret s) w line

/-- A counterexample requires three distinct stages. Incomparable
extensions must differ from one another and from their common past. -/
theorem least_fork (m : Model) (w : m.W) :
    ¬Compares m w ↔ ∃ u v, m.sees w u ∧ m.sees w v ∧
      w ≠ u ∧ w ≠ v ∧ u ≠ v ∧ ¬m.sees u v ∧ ¬m.sees v u := by
  constructor
  · intro fails
    apply Classical.byContradiction
    intro noFork
    apply fails
    apply (prelinear_iff m w).mpr
    intro u v hu hv
    apply Classical.byContradiction
    intro neither
    have uv : ¬m.sees u v := fun h => neither (.inl h)
    have vu : ¬m.sees v u := fun h => neither (.inr h)
    exact noFork ⟨u, v, hu, hv, (fun e => uv (e ▸ hv)), (fun e => vu (e ▸ hu)),
      (fun e => uv (e ▸ m.refl u)), uv, vu⟩
  · rintro ⟨u, v, hu, hv, _, _, _, uv, vu⟩ compares
    exact Or.elim ((prelinear_iff m w).mp compares u v hu hv) uv vu

/-- Jankov's weak excluded middle characterizes a weaker condition.
Two accessible stages need only have some common extension. -/
theorem testable_iff (m : Model) (w : m.W) :
    Testable m w ↔ ∀ u v, m.sees w u → m.sees w v → ∃ z, m.sees u z ∧ m.sees v z := by
  constructor
  · intro h u v hu hv
    cases h (cones m u u) (atom 0) with
    | inl neg => exact False.elim (neg u hu (m.refl u))
    | inr nn =>
      apply Classical.byContradiction
      exact fun missing => nn v hv (fun z vz uz => missing ⟨z, uz, vz⟩)
  · intro join s p
    cases Classical.em (∃ u, m.sees w u ∧ holds (interpret s) p u) with
    | inr absent => exact Or.inl (fun u hu pu => absent ⟨u, hu, pu⟩)
    | inl present =>
      obtain ⟨u, hu, pu⟩ := present
      refine Or.inr ?_
      intro v hv neg
      obtain ⟨z, uz, vz⟩ := join u v hu hv
      exact neg z vz (persists p uz pu)

/-- A frame with two incomparable stages between the initial and final worlds. -/
inductive Stage where
  | start
  | west
  | east
  | finish

open Stage

def diamond : Model where
  W := Stage
  sees x y := x = start ∨ x = y ∨ y = finish
  refl _ := .inr (.inl rfl)
  trans := by
    rintro x y z (a | rfl | rfl) h
    · exact Or.inl a
    · exact h
    · rcases h with impossible | rfl | done
      · cases impossible
      · exact .inr (.inr rfl)
      · exact .inr (.inr done)
  val _ _ := False
  grows := fun _ _ => id

/-- Without a reunion even weak excluded middle fails. Adding a common
last stage restores it for every valuation, while prelinearity still fails. -/
theorem reunion :
    ¬Testable (sample []) Site.root ∧ Testable diamond start ∧ ¬Compares diamond start := by
  refine ⟨?_, (testable_iff ..).mpr ?_, ?_⟩
  · intro h
    obtain ⟨z, left, right⟩ := (testable_iff ..).mp h Site.west Site.east
      (.inl rfl) (.inl rfl)
    rcases left with impossible | rfl
    · cases impossible
    · rcases right with a | b
      · cases a
      · cases b
  · exact fun _ _ _ _ => ⟨finish, .inr (.inr rfl), .inr (.inr rfl)⟩
  · intro h
    rcases (prelinear_iff ..).mp h west east (.inl rfl) (.inl rfl) with
      (a | b | c) | (a | b | c) <;> contradiction

end Philosophy.Logic.Studies.Intermediate
