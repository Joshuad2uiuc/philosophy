module

public import Std
import Philosophy.Logic.Observation.Value

/-!
# Hegel — Sense-certainty

Can the word now in an inscription refer to a particular night even when a reader cannot tell
which night it was?
-/

@[expose] public section
namespace Philosophy.Arguments.SenseCertainty

namespace Reconstruction

/-- A rule for taking a written "now". Its arguments are the date of
    inscription and the date of consultation. At writing they coincide. -/
structure Reading (T : Type) where
  atTime : T → T → T
  original : ∀ t, atTime t t = t

variable {T K : Type}

def stored : Reading T := ⟨fun o _ => o, fun _ => rfl⟩
def fresh : Reading T := ⟨fun _ r => r, fun _ => rfl⟩

def onlyCurrent (u : Reading T) : Prop :=
  ∀ a b r, u.atTime a r = u.atTime b r

def anchored (u : Reading T) : Prop := ∀ o r, u.atTime o r = o

def keeps (P : K → T → Prop) (u : Reading T) : Prop :=
  ∀ o r k, P k o → P k (u.atTime o r)

/-- The strongest identification possible from all true descriptions in
    this stock, even given a reader who knows which are true. -/
def singlesOut (P : K → T → Prop) (o : T) : Prop :=
  ∀ candidate, (∀ k, P k o → P k candidate) → candidate = o

theorem renewed (u : Reading T) :
    onlyCurrent u ↔ ∀ o r, u.atTime o r = r := by
  constructor
  · intro h o r
    exact (h o r r).trans (u.original r)
  · intro h a b r
    exact (h a r).trans (h b r).symm

theorem fresh_criterion (P : K → T → Prop) :
    (∃ u, onlyCurrent u ∧ keeps P u) ↔ ∀ k a b, P k a ↔ P k b := by
  constructor
  · rintro ⟨u, curr, keep⟩ k a b
    have transport : ∀ t r, P k t → P k r := by
      intro t r h
      have eq := (renewed u).mp curr t r
      exact eq ▸ keep t r k h
    exact ⟨transport a b, transport b a⟩
  · intro h
    exact ⟨fresh, fun _ _ _ => rfl, fun o r k => (h k o r).mp⟩

theorem anchor_works (P : K → T → Prop) (u : Reading T) (fixed : anchored u) :
    keeps P u := by
  intro o r k h
  rw [fixed o r]
  exact h

/-- Turn a rival origin with all the same positive reports into a genuine
    rival reading. Its diagonal still respects the original demonstration. -/
theorem identification (P : K → T → Prop) (o : T) :
    (∀ u : Reading T, keeps P u → ∀ r, u.atTime o r = o) ↔ singlesOut P o := by
  constructor
  · classical
    intro allReadings candidate agrees
    let rival : Reading T :=
      { atTime := fun a r => if a = o ∧ r = candidate then candidate else a
        original := by
          intro t
          split
          · rename_i h
            exact h.2.symm
          · rfl }
    have safe : keeps P rival := by
      intro a r k h
      change P k (if a = o ∧ r = candidate then candidate else a)
      split
      · rename_i hit
        exact agrees k (hit.1 ▸ h)
      · exact h
    simpa [rival] using allReadings rival safe candidate
  · intro identifies u safe r
    exact identifies _ (fun k => safe o r k)

theorem complete_stock (P : K → T → Prop) :
    (∀ u : Reading T, keeps P u ↔ anchored u) ↔ ∀ t, singlesOut P t := by
  constructor
  · intro h t
    exact (identification P t).mp (fun u keep => (h u).mp keep t)
  · intro all u
    exact ⟨fun safe o => (identification P o).mpr (all o) u safe, anchor_works P u⟩

/-- A stock admitting explicit denials. True reports now determine the
    whole positive / negative profile, which may still be shared. -/
def signed (P : K → T → Prop) (k : K × Bool) (t : T) : Prop :=
  if k.2 then P k.1 t else ¬ P k.1 t

theorem denials (P : K → T → Prop) (o : T) :
    singlesOut (signed P) o ↔ ∀ t, (∀ k, P k t ↔ P k o) → t = o := by
  constructor
  · intro uniq t agrees
    apply uniq t
    rintro ⟨k, b⟩
    cases b <;> simp [signed, agrees k]
  · intro uniq t agrees
    apply uniq t
    intro k
    have pos : P k o → P k t := agrees (k, true)
    have neg : ¬ P k o → ¬ P k t := agrees (k, false)
    exact ⟨fun h => Classical.byContradiction fun n => neg n h, pos⟩

/-- A decoder sees the current date and the full truth profile supplied
    by the record. It is not told which occasion produced the record. -/
def recoverable (P : K → T → Prop) : Prop :=
  ∃ decode : T → (K → Prop) → T, ∀ o r, decode r (fun k => P k o) = o

theorem record_test (P : K → T → Prop) :
    recoverable P ↔ ∀ t, singlesOut (signed P) t := by
  constructor
  · rintro ⟨decode, right⟩ t
    apply (denials _ _).mpr
    intro s agreement
    have eq : (fun k => P k s) = (fun k => P k t) :=
      funext fun k => propext (agreement k)
    exact (right s t).symm.trans ((congrArg (decode t) eq).trans (right t t))
  · intro unique
    -- The current date supplies a fallback even without a global inhabitant of T.
    have recover (r : T) : Logic.Observation.Recovers (fun t k => P k t) (@id T) :=
      (Logic.Observation.recovers_iff _ _ r).mpr fun s t same =>
        (denials P t).mp (unique t) s (fun k => iff_of_eq (congrFun same k))
    exact ⟨fun r => (recover r).choose, fun o r => (recover r).choose_spec o⟩

/-- A report tied to its context needs no description to keep its
    particular referent. The reader may still be unable to recover it. -/
theorem singular_content (P : K → T → Prop) :
    anchored (stored : Reading T) ∧ keeps P stored :=
  ⟨fun _ _ => rfl, fun _ _ _ h => h⟩

inductive Moment where
  | firstNight | noon | earlierNight
  deriving DecidableEq
open Moment

def night : Moment → Prop := fun t => t ≠ noon
def phase (_ : Unit) : Moment → Prop := night
def date (d t : Moment) : Prop := t = d

theorem inscription :
    phase () (stored.atTime firstNight noon) ∧
    ¬ phase () (fresh.atTime firstNight noon) ∧
    (∀ u : Reading Moment, onlyCurrent u → ¬ keeps phase u) := by
  have yes : phase () firstNight := by simp [phase, night]
  have no : ¬ phase () noon := fun h => h rfl
  exact ⟨yes, no, fun u now keep => no (((fresh_criterion phase).mp
    ⟨u, now, keep⟩ () firstNight noon).mp yes)⟩

theorem two_nights :
    ¬ singlesOut (signed phase) firstNight ∧
    ∃ u : Reading Moment, keeps (signed phase) u ∧ u.atTime firstNight noon ≠ firstNight := by
  have diff : earlierNight ≠ firstNight := by decide
  have agrees : ∀ k, phase k earlierNight ↔ phase k firstNight :=
    fun _ => iff_of_true (by simp [phase, night]) (by simp [phase, night])
  refine ⟨fun h => diff ((denials phase firstNight).mp h earlierNight agrees), ?_⟩
  refine ⟨⟨fun o r => if o = firstNight ∧ r = noon then earlierNight else o,
    by intro t; cases t <;> rfl⟩, ?_, diff⟩
  intro o r k
  rcases k with ⟨k, b⟩
  cases o <;> cases r <;> cases b <;> simp [signed, phase, night]

theorem negation_matters :
    ¬ singlesOut phase noon ∧ singlesOut (signed phase) noon := by
  constructor
  · intro unique
    have bad := unique firstNight (fun _ h => False.elim (h rfl))
    cases bad
  · apply (denials _ _).mpr
    intro t eq
    exact Classical.byContradiction fun h => ((eq ()).mp h) rfl

theorem dated :
    (∀ u : Reading Moment, keeps date u ↔ anchored u) ∧
    (∀ t, singlesOut date t) := by
  have precise : ∀ t, singlesOut date t := fun t _ agrees => agrees t rfl
  exact ⟨(complete_stock date).mpr precise, precise⟩

theorem memory_and_words :
    anchored (stored : Reading Moment) ∧ ¬ recoverable phase ∧ recoverable date := by
  refine ⟨(singular_content phase).1, ?_, (record_test _).mpr ?_⟩
  · exact fun readout => two_nights.1 ((record_test phase).mp readout firstNight)
  · intro t
    exact (denials _ _).mpr fun u same => (same t).mpr rfl

/- §§96–97. A relabeling preserves every predicate of the public stock.
   The names of the predicates stay fixed. A context, when present,
   moves along with the date it supplies. -/

def relabels (P : K → T → Prop) (s : T → T) : Prop :=
  Function.Injective s ∧ Function.Surjective s ∧ ∀ k t, P k (s t) ↔ P k t

def invariant (P : K → T → Prop) (D : T → Prop) : Prop :=
  ∀ s, relabels P s → ∀ t, D (s t) ↔ D t

def picks (D : T → Prop) (o : T) : Prop :=
  D o ∧ ∀ t, D t → t = o

theorem invariant_fixes {P : K → T → Prop} {D : T → Prop} {o : T}
    (uniform : invariant P D) (unique : picks D o) :
    ∀ s, relabels P s → s o = o :=
  fun s hs => unique.2 _ ((uniform s hs o).mpr unique.1)

/-- Every pair of dates with identical reports can be exchanged. This
    uses the assumption that the whole structure consists of unary tests. -/
theorem exchange_iff (P : K → T → Prop) (a b : T) :
    (∃ s, relabels P s ∧ s a = b) ↔ ∀ k, P k b ↔ P k a := by
  constructor
  · rintro ⟨s, hs, rfl⟩ k
    exact hs.2.2 k a
  · classical
    intro same
    let s := fun t => if t = a then b else if t = b then a else t
    have ab : s a = b := by simp [s]
    have ba : s b = a := by by_cases h : b = a <;> simp [s, h]
    have twice (t : T) : s (s t) = t := by
      by_cases ha : t = a
      · rw [ha, ab, ba]
      by_cases hb : t = b
      · rw [hb, ba, ab]
      simp [s, ha, hb]
    have one : Function.Injective s := by
      intro t u eq
      exact (twice t).symm.trans ((congrArg s eq).trans (twice u))
    refine ⟨s, ⟨one, fun t => ⟨s t, twice t⟩, ?_⟩, ab⟩
    intro k t
    by_cases ha : t = a
    · rw [ha, ab]
      exact same k
    by_cases hb : t = b
    · rw [hb, ba]
      exact (same k).symm
    simp [s, ha, hb]

theorem fixed_iff (P : K → T → Prop) (o : T) :
    (∀ s, relabels P s → s o = o) ↔ singlesOut (signed P) o := by
  rw [denials]
  constructor
  · intro fixed t agrees
    obtain ⟨s, hs, so⟩ := (exchange_iff P o t).mpr agrees
    exact so.symm.trans (fixed s hs)
  · intro uniq s hs
    exact uniq _ (fun k => hs.2.2 k o)

/-- Use the entire pattern of answers at the origin as the description.
    The converse makes no promise that a finite sentence expresses it. -/
theorem invariant_iff (P : K → T → Prop) (o : T) :
    (∃ D, invariant P D ∧ picks D o) ↔ singlesOut (signed P) o := by
  constructor
  · rintro ⟨D, uniform, unique⟩
    exact (fixed_iff P o).mp (invariant_fixes uniform unique)
  · intro unique
    refine ⟨fun t => ∀ k, P k t ↔ P k o, ?_, fun _ => Iff.rfl, (denials P o).mp unique⟩
    intro s hs t
    exact ⟨fun h k => (hs.2.2 k t).symm.trans (h k), fun h k => (hs.2.2 k t).trans (h k)⟩

/-- Unlike a stock of date names, 'nowAt' needs one relation and a
    supplied context. Moving both arguments preserves this one rule. -/
def nowAt (c t : T) : Prop := t = c

def jointInvariant (P : K → T → Prop) (R : T → T → Prop) : Prop :=
  ∀ s, relabels P s → ∀ c t, R (s c) (s t) ↔ R c t

theorem context_rule (P : K → T → Prop) :
    jointInvariant P nowAt ∧ ∀ c : T, picks (nowAt c) c := by
  constructor
  · exact fun s hs c t => ⟨fun h => hs.1 h, fun h => congrArg s h⟩
  · exact fun _ => ⟨rfl, fun _ h => h⟩

theorem writing_night :
    (¬ ∃ D, invariant phase D ∧ picks D firstNight) ∧
    (∃ D, invariant phase D ∧ picks D noon) ∧
    jointInvariant phase nowAt ∧
    picks (nowAt (stored.atTime firstNight noon)) firstNight ∧
    picks (nowAt (fresh.atTime firstNight noon)) noon :=
  ⟨fun h => two_nights.1 ((invariant_iff _ _).mp h),
   (invariant_iff _ _).mpr negation_matters.2, (context_rule phase).1,
   (context_rule phase).2 firstNight, (context_rule phase).2 noon⟩

end Reconstruction

end Philosophy.Arguments.SenseCertainty
end
