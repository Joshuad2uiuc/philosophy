module

public import Std

/-!
# McTaggart — The unreality of time

Does giving each tense a date resolve McTaggart’s difficulty, or does it presuppose the
succession under dispute?
-/

@[expose] public section
namespace Philosophy.Arguments.UnrealityOfTime

namespace Reconstruction

inductive Tense where
  | past | present | future
  deriving DecidableEq
open Tense

variable {E T I L : Type}

/-- The event argument is first. A profile records every event's tense
    at a single assessment date. -/
def profile (S : E → T → Tense) (t : T) : E → Tense := fun e => S e t

def represents (S : E → T → Tense) (index : T → I) : Prop :=
  ∃ readout : E → I → Tense, ∀ e t, readout e (index t) = S e t

theorem index_criterion (S : E → T → Tense) (index : T → I) :
    represents S index ↔ ∀ t u, index t = index u → profile S t = profile S u := by
  constructor
  · rintro ⟨readout, works⟩ t u eq
    funext e
    exact (works e t).symm.trans ((congrArg (readout e) eq).trans (works e u))
  · intro invariant
    classical
    let chooseDate : I → Option T := fun i =>
      if h : ∃ t, index t = i then some h.choose else none
    let readout : E → I → Tense := fun e i =>
      match chooseDate i with
      | some t => S e t
      | none => present
    refine ⟨readout, ?_⟩
    intro e t
    have h : ∃ u, index u = index t := ⟨t, rfl⟩
    have pick : chooseDate (index t) = some h.choose := dite_eq_left h
    simp only [readout, pick]
    exact congrFun (invariant h.choose t h.choose_spec) e

def changes (S : E → T → Tense) : Prop :=
  ∃ e t u, S e t ≠ S e u

theorem erasure (S : E → T → Tense) :
    represents S (fun _ => ()) ↔ ¬ changes S := by
  rw [index_criterion]
  constructor
  · rintro eq ⟨e, t, u, ne⟩
    exact ne (congrFun (eq t u rfl) e)
  · intro fixed t u _
    funext e
    exact Classical.byContradiction fun ne => fixed ⟨e, t, u, ne⟩

theorem no_merger {S : T → T → Tense}
    (presentAt : ∀ e t, S e t = present ↔ e = t) (index : T → I) :
    represents S index ↔ Function.Injective index := by
  rw [index_criterion]
  constructor
  · intro invariant t u h
    apply (presentAt t u).mp
    exact (congrFun (invariant t u h) t).symm.trans ((presentAt t t).mpr rfl)
  · intro inj t u eq
    exact congrArg (profile S) (inj eq)

/- A two-sided B-order supplies a concrete semantics for the reply.
   The zero point can be chosen as the death of Queen Anne. -/
def series (e t : Int) : Tense :=
  if e < t then past else if e = t then present else future

def was (P : Int → Prop) (t : Int) := ∃ u, u < t ∧ P u
def will (P : Int → Prop) (t : Int) := ∃ u, t < u ∧ P u

theorem present_unique (e t : Int) : series e t = present ↔ e = t := by
  unfold series
  split
  · simp; omega
  · split <;> simp_all

theorem successive (e : Int) :
    was (fun u => series e u = future) e ∧ series e e = present ∧
    will (fun u => series e u = past) e ∧
    (∀ t, ¬ (series e t = future ∧ series e t = past)) := by
  refine ⟨⟨e - 1, by omega, ?_⟩, (present_unique e e).mpr rfl,
    ⟨e + 1, by omega, ?_⟩, ?_⟩
  · change series e (e - 1) = future
    unfold series
    split
    · omega
    · split
      · omega
      · rfl
  · change series e (e + 1) = past
    unfold series
    split
    · rfl
    · omega
  · rintro t ⟨h, k⟩
    cases h.symm.trans k

theorem real_variation : changes series := by
  refine ⟨0, -1, 0, ?_⟩
  decide

theorem indexed_reply :
    represents series id ∧ ¬ represents series (fun _ => ()) ∧
    (∀ t : Int, series 0 t = present ↔ t = 0) := by
  exact ⟨⟨series, fun _ _ => rfl⟩, fun h => (erasure series).mp h real_variation,
    fun t => (present_unique 0 t).trans eq_comm⟩

/-- Two tenses can be true of the same event at different assessment
points. Compressing the assessments into one code poses a stronger
question. Do separate predications at that code share a witness? -/
def applicable (S : E → T → Tense) (code : T → I)
    (c : I) (e : E) (P : Tense → Prop) : Prop :=
  ∃ t, code t = c ∧ P (S e t)

def sharedWitness (S : E → T → Tense) (code : T → I) : Prop :=
  ∀ c e P Q, applicable S code c e P → applicable S code c e Q →
    applicable S code c e (fun a => P a ∧ Q a)

theorem shared_criterion (S : E → T → Tense) (code : T → I) :
    sharedWitness S code ↔ represents S code := by
  rw [index_criterion]
  constructor
  · intro same t u eq
    funext e
    obtain ⟨_, _, ht, hu⟩ := same (code u) e (fun a => S e t = a) (fun a => S e u = a)
      ⟨t, eq, rfl⟩ ⟨u, rfl, rfl⟩
    exact ht.trans hu.symm
  · rintro agree c e P Q ⟨t, ht, pt⟩ ⟨u, hu, qu⟩
    have eq : S e u = S e t := congrFun (agree u t (hu.trans ht.symm)) e
    exact ⟨t, ht, pt, eq ▸ qu⟩

theorem distinct_assessments (e : Int) :
    let said := applicable series (fun _ => ()) () e
    said (· = future) ∧ said (· = present) ∧ said (· = past) ∧
      ¬ said (fun a => a = future ∧ a = past) ∧ sharedWitness series id := by
  obtain ⟨⟨u, _, hu⟩, now, ⟨v, _, hv⟩, clash⟩ := successive e
  refine ⟨⟨u, rfl, hu⟩, ⟨e, rfl, now⟩, ⟨v, rfl, hv⟩, ?_,
    (shared_criterion _ _).mpr indexed_reply.1⟩
  exact fun ⟨t, _, h⟩ => clash t h

/-- The relation between dates is reconstructible from the table. Its
    truth is independent of the assessment point. -/
theorem earlier_from_tenses (e f : Int) :
    e < f ↔ ∃ t, series e t = present ∧ series f t = future := by
  constructor
  · intro lt
    refine ⟨e, (present_unique e e).mpr rfl, ?_⟩
    unfold series
    split
    · omega
    · split
      · omega
      · rfl
  · rintro ⟨t, here, later⟩
    have eq := (present_unique e t).mp here
    unfold series at later
    split at later
    · cases later
    · split at later
      · cases later
      · omega

/-- Dates after the only recorded event can be merged. -/
theorem sparse_calendar :
    ∃ index : Int → Tense,
      represents (fun (_ : Unit) => series 0) index ∧ index 1 = index 2 ∧
      ¬ represents series index := by
  refine ⟨series 0, ⟨fun _ tag => tag, fun _ _ => rfl⟩, by decide, ?_⟩
  intro full
  have inj := (no_merger present_unique _).mp full
  exact (by decide : (1 : Int) ≠ 2) (inj (by decide : series 0 1 = series 0 2))

/- At each level a qualifier must distinguish every difference that
   matters below. The higher level's whole profile is available. -/
structure Account (L T : Type) where
  view : L → T → T → Tense
  higher : L → L → Prop
  basic : L → Prop

def transfer (a : Account L T) (l h : L) : Prop :=
  a.higher l h ∧ represents (a.view l) (profile (a.view h))

theorem variation_rises {a : Account L T} {l h : L} (edge : transfer a l h)
    (diff : changes (a.view l)) : changes (a.view h) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨e, t, u, ne⟩ := diff
  have equal := (index_criterion _ _).mp ((erasure _).mpr no) t u rfl
  exact ne (congrFun ((index_criterion _ _).mp edge.2 t u equal) e)

/-- Stop at a static account or at an explicitly allowed primitive.
    Otherwise a higher level must supply the differences in tense. -/
def explains (a : Account L T) : Nat → L → Prop
  | 0, l => ¬ changes (a.view l) ∨ a.basic l
  | n + 1, l => (¬ changes (a.view l) ∨ a.basic l) ∨
      ∃ h, transfer a l h ∧ explains a n h

def reaches (a : Account L T) : Nat → L → Prop
  | 0, l => a.basic l
  | n + 1, l => a.basic l ∨ ∃ h, transfer a l h ∧ reaches a n h

theorem stopping_rule (a : Account L T) (n : Nat) (l : L)
    (varies : changes (a.view l)) : explains a n l ↔ reaches a n l := by
  induction n generalizing l with
  | zero => simp [explains, reaches, varies]
  | succ n ih =>
    rw [explains, reaches]
    constructor
    · rintro ((static | initial) | ⟨h, edge, next⟩)
      · exact False.elim (static varies)
      · exact .inl initial
      · exact .inr ⟨h, edge, (ih h (variation_rises edge varies)).mp next⟩
    · rintro (initial | ⟨h, edge, next⟩)
      · exact .inl (.inr initial)
      · exact .inr ⟨h, edge, (ih h (variation_rises edge varies)).mpr next⟩

theorem regress (a : Account L T) (denied : ∀ k, ¬ a.basic k) (l : L)
    (varies : changes (a.view l)) : ¬ ∃ n, explains a n l := by
  rintro ⟨n, done⟩
  have no : ∀ k, ¬ reaches a n k := by
    clear done
    induction n with
    | zero => exact denied
    | succ n ih =>
      rintro k (base | ⟨h, _, path⟩)
      · exact denied k base
      · exact ih h path
  exact no l ((stopping_rule a n l varies).mp done)

/- The rival accepts indefinitely repeatable local qualifications. -/
def tower (base : Nat → Prop) : Account Nat Int where
  view := fun _ => series
  higher := fun i j => j = i + 1
  basic := base

theorem higher_step (base : Nat → Prop) (i j : Nat) :
    transfer (tower base) i j ↔ j = i + 1 := by
  exact ⟨fun e => e.1, fun eq => ⟨eq, fun e codes => codes e, fun _ _ => rfl⟩⟩

theorem endless :
    let a := tower (fun _ => False)
    (∀ i, ∃ j, transfer a i j) ∧ (∀ i, ¬ ∃ n, explains a n i) := by
  exact ⟨fun i => ⟨i + 1, (higher_step _ _ _).mpr rfl⟩,
    fun i => regress _ (fun _ h => h) i real_variation⟩

theorem finite_stop (n i b : Nat) :
    explains (tower (fun j => j = b)) n i ↔ i ≤ b ∧ b ≤ i + n := by
  rw [stopping_rule _ n i real_variation]
  induction n generalizing i with
  | zero =>
    change i = b ↔ _
    omega
  | succ n ih =>
    rw [reaches]
    simp only [higher_step, ih]
    change i = b ∨ _ ↔ _
    constructor
    · rintro (eq | ⟨j, jnext, h, k⟩) <;> omega
    · intro h
      by_cases eq : i = b
      · exact .inl eq
      · exact .inr ⟨i+1, rfl, by omega, by omega⟩

end Reconstruction

end Philosophy.Arguments.UnrealityOfTime
end
