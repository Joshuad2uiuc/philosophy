module

public import Init

/-!
# Comprehension, extension and conversion at Port-Royal

Arnauld and Nicole, Logic I.5–6 and II.17–20. We model an idea by a selection
of required attributes. Its extension is relative to a collection of individuals.
A collection of drawings lets us vary the available instances while holding
the attributes fixed. The drawings and the test for recovering requirements
from instances are our constructions.

The universal judgments below test inclusion and exclusion. We state existence
separately to identify what the particular converse requires. These tests leave
aside the authors' account of the mental act of judging.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.PortRoyal

variable {D F : Type}

/-- The comprehension of an idea, represented by its required attributes. -/
abbrev Idea (F : Type) := F → Prop

def single (f : F) : Idea F := fun g => g = f

def combine (a b : Idea F) : Idea F := fun f => a f ∨ b f

/-- An idea can include another's requirements and add some of its own. -/
def Contains (a b : Idea F) : Prop := ∀ f, b f → a f

structure Collection (D F : Type) where
  present : D → Prop
  has : D → F → Prop

variable (m : Collection D F) (s p : Idea F)

def Ext (x : D) : Prop := m.present x ∧ ∀ f, s f → m.has x f

def Every : Prop := ∀ x, Ext m s x → Ext m p x

def SomeAre : Prop := ∃ x, Ext m s x ∧ Ext m p x

def No : Prop := ∀ x, Ext m s x → ¬ Ext m p x

theorem ext_single (f : F) (x : D) :
    Ext m (single f) x ↔ m.present x ∧ m.has x f :=
  ⟨fun h => ⟨h.1, h.2 f rfl⟩, fun h => ⟨h.1, by rintro _ rfl; exact h.2⟩⟩

theorem ext_combine (x : D) :
    Ext m (combine s p) x ↔ Ext m s x ∧ Ext m p x := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun f hf => h.2 f (.inl hf)⟩, ⟨h.1, fun f hf => h.2 f (.inr hf)⟩⟩
  · rintro ⟨a, b⟩
    exact ⟨a.1, fun f hf => Or.elim hf (a.2 f) (b.2 f)⟩

/-- More requirements give at most as many instances, by inclusion. -/
theorem extension_reverses (h : Contains s p) : Every m s p :=
  fun _ x => ⟨x.1, fun f hf => x.2 f (h f hf)⟩

/-- When does agreement across all instances reveal the required attributes?
A common attribute supplies the crucial test, using the idea requiring it alone. -/
theorem recover_comprehension_iff :
    (∀ q, Every m s q → Contains s q) ↔
      ∀ f, (∀ x, Ext m s x → m.has x f) → s f := by
  constructor
  · intro recovers f shared
    exact recovers (single f) (fun x h => (ext_single m f x).mpr ⟨h.1, shared x h⟩) f rfl
  · intro common q h f required
    exact common f (fun x hx => (h x hx).2 f required)

/-- II.17, axioms II and IV. An affirmation attributes the whole predicate
to each subject. Restricting the predicate to those subjects then picks out
exactly the subject instances. -/
theorem affirmation (h : Every m s p) :
    (∀ x, Ext m s x → ∀ f, p f → m.has x f) ∧
    ∀ x, Ext m (combine s p) x ↔ Ext m s x := by
  refine ⟨fun x hx => (h x hx).2, fun x => ?_⟩
  rw [ext_combine]
  exact ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩

/-- II.18, rule I, with the existence assumption exposed. -/
theorem particular_converse_iff (h : Every m s p) :
    SomeAre m p s ↔ ∃ x, Ext m s x :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, h x hx, hx⟩⟩

/-- II.20, rule III. Universal exclusion converts without a witness. -/
theorem negative_converse : No m s p ↔ No m p s :=
  ⟨fun h x hp hs => h x hs hp, fun h x hs hp => h x hp hs⟩

namespace Drawings

inductive Picture where
  | plainEquilateral | blueScalene | blueSquare

inductive Mark where
  | threeSides | equalSides | blue

open Picture Mark

/-- The square and the equilateral triangle each have all their sides equal. -/
def marks (x : Picture) : Mark → Prop
  | threeSides => x ≠ blueSquare
  | equalSides => x ≠ blueScalene
  | blue => x ≠ plainEquilateral

def page (showScalene showEquilateral : Bool) : Collection Picture Mark where
  present x := match x with
    | plainEquilateral => showEquilateral = true
    | blueScalene => showScalene = true
    | blueSquare => True
  has := marks

def triangle := single threeSides
def equalSided := single equalSides
def blueFigure := single blue
def equilateral := combine triangle equalSided
def full := page true true

theorem equilateral_is_triangle (m : Collection Picture Mark) :
    Every m equilateral triangle :=
  extension_reverses m _ _ (fun _ h => .inl h)

/-- Removing the scalene drawing hides the distinction in extension.
On the full page the two triangles between them expose every extra mark. -/
theorem hidden_difference :
    ¬ Contains triangle equilateral ∧
    (∀ x, Ext (page false true) triangle x ↔ Ext (page false true) equilateral x) ∧
    (∃ x, Ext full triangle x ∧ ¬ Ext full equilateral x) ∧
    (∀ q, Every full triangle q → Contains triangle q) := by
  refine ⟨fun h => ?_, ?_, ⟨blueScalene, ?_⟩, (recover_comprehension_iff ..).mpr ?_⟩
  · have bad : equalSides = threeSides := h equalSides (.inr rfl)
    contradiction
  · intro x
    cases x <;> simp [triangle, equilateral, equalSided, ext_combine, ext_single, page, marks]
  · simp [full, triangle, equilateral, equalSided, ext_combine, ext_single, page, marks]
  · intro f shared
    cases f with
    | threeSides => rfl
    | equalSides =>
      exact False.elim (shared blueScalene (by simp [full, triangle, ext_single, page, marks]) rfl)
    | blue =>
      exact False.elim (shared plainEquilateral (by simp [full, triangle, ext_single, page, marks]) rfl)

/-- Conversion to a particular affirmative succeeds on the full page.
Removing the sole equilateral triangle retains the inclusion alone. -/
theorem affirmative_limit :
    Every full equilateral triangle ∧ SomeAre full triangle equilateral ∧
    ¬ Every full triangle equilateral ∧
    Every (page true false) equilateral triangle ∧
    ¬ SomeAre (page true false) triangle equilateral := by
  refine ⟨equilateral_is_triangle _, ?_, ?_, equilateral_is_triangle _, ?_⟩
  · apply (particular_converse_iff _ _ _ (equilateral_is_triangle _)).mpr
    exact ⟨plainEquilateral, by
      simp [full, equilateral, triangle, equalSided, ext_combine, ext_single, page, marks]⟩
  · obtain ⟨x, yes, no⟩ := hidden_difference.2.2.1
    exact fun h => no (h x yes)
  · rw [particular_converse_iff _ _ _ (equilateral_is_triangle _)]
    rintro ⟨x, hx⟩
    cases x <;> simp [equilateral, triangle, equalSided, ext_combine, ext_single, page, marks] at hx

/-- II.19, axiom V. Denying the combined predicate leaves both its
components possible. The square witnesses that the predicate itself applies. -/
theorem negative_whole :
    No full triangle (combine blueFigure equalSided) ∧
    No full (combine blueFigure equalSided) triangle ∧
    SomeAre full triangle blueFigure ∧ SomeAre full triangle equalSided ∧
    Ext full (combine blueFigure equalSided) blueSquare := by
  have none : No full triangle (combine blueFigure equalSided) := by
    intro x
    cases x <;> simp [full, triangle, blueFigure, equalSided, ext_combine, ext_single, page, marks]
  refine ⟨none, (negative_converse ..).mp none, ⟨blueScalene, ?_⟩, ⟨plainEquilateral, ?_⟩, ?_⟩
  all_goals simp [full, triangle, blueFigure, equalSided, ext_combine, ext_single, page, marks]

end Drawings
end Philosophy.Logic.Studies.PortRoyal
