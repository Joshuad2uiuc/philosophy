module

public import Init

/-!
# Three historical arguments

The syllogistic fragment uses extensions of terms. The Stoic example
instead compares two whole assertibles across admissible situations.
The last section reconstructs one test of a reason in Dignāga's wheel.
Each model has its own vocabulary and its own limits.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Traditions

namespace Syllogistic

variable {α : Type}

/-- Subject term first. This interpretation admits empty terms. -/
def every (s p : α → Prop) := ∀ x, s x → p x

def overlap (s p : α → Prop) := ∃ x, s x ∧ p x

/-- First figure, Prior Analytics I.4. No witness is needed for inclusion. -/
theorem barbara {s m p : α → Prop} (major : every m p) (minor : every s m) :
    every s p :=
  fun x sx => major x (minor x sx)

/-- Exposition in the third figure, Prior Analytics I.6. Pick one M. -/
theorem darapti {m p r : α → Prop} (live : ∃ x, m x)
    (major : every m p) (minor : every m r) : overlap r p := by
  obtain ⟨x, mx⟩ := live
  exact ⟨x, minor x mx, major x mx⟩

/-- At a fixed middle term, allowing arbitrary extensions of the two
outer terms makes existence exactly the extra condition. -/
theorem darapti_iff (m : α → Prop) :
    (∀ p r, every m p → every m r → overlap r p) ↔ ∃ x, m x := by
  constructor
  · intro h
    obtain ⟨x, mx, _⟩ := h m m (fun _ v => v) (fun _ v => v)
    exact ⟨x, mx⟩
  · exact fun live _ _ => darapti live

/-- Two populated yet disjoint outer terms. The middle term is empty. -/
theorem empty_middle :
    let m := fun _ : Bool => False
    let p := fun x => x = true
    let r := fun x => x = false
    ¬(∀ a b, every m a → every m b → overlap b a) ∧
    every m p ∧ every m r ∧ (∃ x, p x) ∧ (∃ x, r x) ∧ ¬overlap r p := by
  refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, ⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  · intro h
    exact ((darapti_iff _).mp h).elim (fun _ absurd => absurd)
  rintro ⟨x, hx, hy⟩
  exact Bool.false_ne_true (hx.symm.trans hy)

end Syllogistic

namespace Stoic

variable {Situation : Type} {p q : Situation → Prop}

/-- A modern rendering of necessary exclusivity in Bobzien's account.
The type indexes the situations under consideration. -/
def alternatives (p q : Situation → Prop) :=
  ∀ s, (p s ∧ ¬q s) ∨ (q s ∧ ¬p s)

/-- Diogenes Laertius VII.81, fourth indemonstrable. -/
theorem fourth (h : alternatives p q) (s : Situation) (hp : p s) : ¬q s := by
  rcases h s with ⟨_, hn⟩ | ⟨_, hn⟩
  · exact hn
  · exact (hn hp).elim

/-- The fifth needs only coverage. -/
theorem fifth (cover : ∀ s, p s ∨ q s) (s : Situation) (hp : ¬p s) : q s :=
  (cover s).resolve_left hp

/-- With coverage granted, requiring the fourth inference everywhere
recovers exactly the stronger disjunction. -/
theorem fourth_iff (cover : ∀ s, p s ∨ q s) :
    (∀ s, p s → ¬q s) ↔ alternatives p q := by
  constructor
  · intro rule s
    exact (cover s).elim (fun hp => .inl ⟨hp, rule s hp⟩)
      (fun hq => .inr ⟨hq, fun hp => rule s hp hq⟩)
  · exact fourth

/-- Two lamps with a changeover switch. Wiring the left lamp to stay
on defeats the fourth inference when the right lamp switches on. -/
theorem lamps :
    let left := fun _ : Bool => True
    let right := fun s => s = true
    let switched := fun s => s = false
    alternatives switched right ∧ (∀ s, switched s → ¬right s) ∧
    (∀ s, left s ∨ right s) ∧ (left false ∧ ¬right false) ∧
    ¬(∀ s, left s → ¬right s) ∧ ¬alternatives left right := by
  have cover : ∀ s : Bool, True ∨ s = true := fun _ => .inl trivial
  have fail : ¬(∀ s : Bool, True → ¬s = true) := fun h => h true trivial rfl
  have ok : alternatives (fun s : Bool => s = false) (fun s => s = true) := by
    intro s
    cases s <;> simp
  exact ⟨ok, fourth ok, cover, ⟨trivial, Bool.false_ne_true⟩, fail,
    fun h => fail ((fourth_iff cover).mpr h)⟩

end Stoic

namespace Wheel

/-!
Dignāga's wheel of reasons, following Brendan Gillon's presentation.
We separate what is checked on *other* cases from the unrestricted
claim in the similarity example. The two predicates are stipulated
extensions. They do not encode how a reason becomes known.
-/

structure Argument (α : Type) where
  subject : α
  reason : α → Prop
  target : α → Prop

variable {α : Type}

def similar (a : Argument α) (x : α) := x ≠ a.subject ∧ a.target x
def dissimilar (a : Argument α) (x : α) := x ≠ a.subject ∧ ¬a.target x

/-- The reason holds of the subject, occurs among like examples
(whether throughout or only in part), and occurs in no unlike example.
An empty class of like examples cannot supply the required witness. -/
def comparisons (a : Argument α) :=
  a.reason a.subject ∧ (∃ x, similar a x ∧ a.reason x) ∧
    ∀ x, dissimilar a x → ¬a.reason x

/-- The unrestricted content of the similarity statement. -/
def generalization (a : Argument α) := ∀ x, a.reason x → a.target x

/-- For a reason passing the comparisons, the step from the observed
distribution to the unrestricted rule still carries the very issue at
stake. We assume a determinate classification of the comparison cases. -/
theorem scope (a : Argument α) (pass : comparisons a)
    (classify : ∀ x, x ≠ a.subject → a.target x ∨ ¬a.target x)
    [DecidableEq α] : generalization a ↔ a.target a.subject := by
  constructor
  · exact fun all => all _ pass.1
  · intro thesis x hx
    by_cases e : x = a.subject
    · exact e.symm ▸ thesis
    · exact (classify x e).resolve_right (fun no => pass.2.2 x ⟨e, no⟩ hx)

/-- If only the subject carries the reason, even a true universal
claim cannot supply an independent positive example. -/
theorem isolated (a : Argument α) (only : ∀ x, a.reason x → x = a.subject) :
    ¬comparisons a := by
  rintro ⟨_, ⟨x, hx, hr⟩, _⟩
  exact hx.1 (only x hr)

inductive Item where
  | sound | pot | lightning | space
  deriving DecidableEq

open Item

/-- Sound and the pot depend directly on effort. The pot and lightning
are transient. Space is classed as eternal. The flag varies the disputed
classification of sound alone. Lightning is an added comparison. -/
def effort (transient : Bool) : Argument Item where
  subject := sound
  reason x := x = sound ∨ x = pot
  target x := x = pot ∨ x = lightning ∨ (x = sound ∧ transient = true)

/-- A mixed distribution on the similar side suffices. -/
theorem pot_and_lightning (b : Bool) :
    comparisons (effort b) ∧ similar (effort b) lightning ∧
    ¬(effort b).reason lightning ∧ dissimilar (effort b) space := by
  refine ⟨⟨.inl rfl, ⟨pot, ⟨by simp [effort], .inl rfl⟩, .inr rfl⟩, ?_⟩,
    ⟨by simp [effort], .inr (.inl rfl)⟩, by simp [effort], ⟨by simp [effort], ?_⟩⟩
  · intro x unlike reason
    exact reason.elim unlike.1 (fun e => unlike.2 (.inl e))
  · simp [effort]

/-- Agreement on every comparison leaves the subject open if we drop
the unrestricted statement. This weakening is our experiment. -/
theorem sound_open :
    comparisons (effort true) ∧ comparisons (effort false) ∧
    (∀ x, x ≠ sound → ((effort true).target x ↔ (effort false).target x)) ∧
    generalization (effort true) ∧ ¬generalization (effort false) := by
  refine ⟨(pot_and_lightning true).1, (pot_and_lightning false).1, ?_, ?_, ?_⟩
  · intro x ne
    simp [effort, ne]
  · intro x h
    rcases h with e | e
    · exact .inr (.inr ⟨e, rfl⟩)
    · exact .inl e
  · intro h
    have bad := h sound (.inl rfl)
    simp [effort] at bad

/-- Grant the proponent's thesis for this test. Audibility still
cannot provide a positive example distinct from sound. -/
theorem audibility :
    let a : Argument Item := ⟨sound, (· = sound), fun x => x = sound ∨ x = space⟩
    a.reason a.subject ∧ generalization a ∧ ¬comparisons a :=
  ⟨rfl, fun _ h => .inl h, isolated _ (fun _ h => h)⟩

end Wheel
end Philosophy.Logic.Studies.Traditions
