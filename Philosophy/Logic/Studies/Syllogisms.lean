module

public import Init

/-!
# Who falls under a syllogism's middle term?

We test two issues with predicates on individuals. First, what happens to
affirmative syllogisms when a subject is empty or merely possible?
Second, when does reversing a negative premise preserve its truth?

These are semantic reconstructions. Al-Fārābī's modal discussion survives
indirectly. We follow Hodges's translation of the report by Ibn Rushd.
For Avicenna we distinguish the temporal readings in Strobino's account.
The labels Darapti, Barbara and Cesare are later mnemonic names.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Syllogisms

universe u v

abbrev Term (α : Type u) := α → Prop

variable {α : Type u}

/-- Bare inclusion allows an empty subject. -/
def Within (S P : Term α) : Prop := ∀ x, S x → P x

/-- The affirmative universal with existential import. -/
def Every (S P : Term α) : Prop := (∃ x, S x) ∧ Within S P

def SomeBoth (S P : Term α) : Prop := ∃ x, S x ∧ P x

namespace Farabi

/-- Conversion supplies a witness for the third figure. -/
theorem convert_affirmative {B C : Term α} (h : Every B C) : SomeBoth C B := by
  obtain ⟨⟨x, bx⟩, sub⟩ := h
  exact ⟨x, sub x bx, bx⟩

theorem darapti {A B C : Term α} (major : Within B A) (minor : Every B C) :
    SomeBoth C A := by
  obtain ⟨x, cx, bx⟩ := convert_affirmative minor
  exact ⟨x, cx, major x bx⟩

/-- With both premises read as inclusions, nonemptiness of the common
subject is exactly what licenses Darapti uniformly in the other terms. -/
theorem darapti_iff (B : Term α) :
    (∀ A C, Within B A → Within B C → SomeBoth C A) ↔ ∃ x, B x := by
  constructor
  · intro all
    obtain ⟨x, bx, _⟩ := all B B (fun _ h => h) (fun _ h => h)
    exact ⟨x, bx⟩
  · exact fun witness _ _ major minor => darapti major ⟨witness, minor⟩

/-- The contrast survives when each of the two end terms has members. -/
theorem empty_middle :
    let B := fun _ : Bool => False
    let A := fun x : Bool => x = false
    let C := fun x : Bool => x = true
    (∃ x, A x) ∧ (∃ x, C x) ∧ Within B A ∧ Within B C ∧
      ¬Every B C ∧ ¬SomeBoth C A := by
  refine ⟨⟨false, rfl⟩, ⟨true, rfl⟩, fun _ h => h.elim, fun _ h => h.elim,
    fun h => h.1.elim (fun _ impossible => impossible), ?_⟩
  rintro ⟨x, hx, hy⟩
  exact Bool.false_ne_true (hy.symm.trans hx)

/-- Cases admitted by the major premise include actual Bs and any further
cases admitted by the interpretation of its subject. -/
def rangeOf (actualB further : Term α) : Term α :=
  fun x => actualB x ∨ further x

/-- Extensional test for modal Barbara. The minor supplies possible Bs.
Which range makes the direct inference work for every choice of the other
terms? The range is assumed inhabited, so the major is a genuine constraint.
We vary possible A as a unary predicate, without positing a modal calculus. -/
theorem barbara_iff (possibleB rangeB : Term α) (live : ∃ x, rangeB x) :
    (∀ C possibleA, Every C possibleB → Every rangeB possibleA → Every C possibleA) ↔
    Within possibleB rangeB := by
  constructor
  · intro rule x possible
    have single : Every (fun y => y = x) possibleB :=
      ⟨⟨x, rfl⟩, fun _ eq => eq.symm ▸ possible⟩
    exact (rule _ rangeB single ⟨live, fun _ h => h⟩).2 x rfl
  · intro covers _ _ minor major
    exact ⟨minor.1, fun x cx => major.2 x (covers x (minor.2 x cx))⟩

/-- Reading the middle subject as actual or possible suffices. -/
theorem widened_barbara {C actualB possibleB possibleA : Term α}
    (minor : Every C possibleB)
    (major : Every (rangeOf actualB possibleB) possibleA) : Every C possibleA :=
  (barbara_iff possibleB _ major.1).mpr (fun _ h => .inr h) C possibleA minor major

/-- The trainee could be a pilot. The current pilot can instruct.
The trainee cannot instruct in this model. Widening the major would
exclude the model by demanding an additional premise about the trainee. -/
theorem trainee :
    let trainee := fun x : Bool => x = false
    let pilot := fun x : Bool => x = true
    let canPilot := fun _ : Bool => True
    let canTeach := fun x : Bool => x = true
    Every trainee canPilot ∧ Every pilot canTeach ∧
    ¬Every trainee canTeach ∧ ¬Every (rangeOf pilot canPilot) canTeach := by
  refine ⟨⟨⟨false, rfl⟩, fun _ _ => trivial⟩, ⟨⟨true, rfl⟩, fun _ h => h⟩, ?_, ?_⟩
  · exact fun h => Bool.false_ne_true (h.2 false rfl)
  · exact fun h => Bool.false_ne_true (h.2 false (.inr trivial))

end Farabi

namespace Avicenna

/-- The same individuals exist throughout the period. A description
can apply to an individual at some times and fail at others. -/
abbrev History (α : Type u) (τ : Type v) := α → τ → Prop

variable {τ : Type v}

def ever (A : History α τ) : Term α := fun x => ∃ t, A x t

def always (A : History α τ) : Term α := fun x => ∀ t, A x t

/-- The one-sided absolute affirmative, with an inhabited subject.
The two descriptions need not apply at the same instant. -/
def OnceEach (A B : History α τ) : Prop := Every (ever A) (ever B)

/-- The one-sided absolute negative. No bearer of A is always B. -/
def NotAlways (A B : History α τ) : Prop :=
  Within (ever A) (fun x => ¬always B x)

/-- The temporal reading on which A and B never apply together. -/
def Apart (A B : History α τ) : Prop := ∀ x t, A x t → ¬B x t

/-- Cesare has the middle term B as predicate twice. For a fixed true
negative major, the second-figure step works uniformly in the minor
subject exactly when the reversed negative holds. For the converse
we can pick a single bearer as the subject of the minor premise. -/
theorem cesare_iff_conversion (A B : History α τ) :
    (NotAlways A B → ∀ C, OnceEach C B → NotAlways C A) ↔
    (NotAlways A B → NotAlways B A) := by
  constructor
  · intro rule major x bx
    let C : History α τ := fun y _ => y = x
    obtain ⟨t, ht⟩ := bx
    have minor : OnceEach C B := by
      refine ⟨⟨x, t, rfl⟩, ?_⟩
      rintro y ⟨_, eq⟩
      change y = x at eq
      exact eq.symm ▸ (show ever B x from ⟨t, ht⟩)
    exact rule major C minor x ⟨t, rfl⟩
  · exact fun convert major _ minor x cx => convert major x (minor.2 x cx)

/-- Both animals are awake at the first time and asleep at the second.
The cat sleeps at least once and remains an animal throughout. -/
theorem sleeping_cat :
    let animal := fun _ _ : Bool => True
    let asleep := fun _ t : Bool => t = true
    let cat := fun x _ : Bool => x = false
    NotAlways animal asleep ∧ OnceEach cat asleep ∧
      ¬NotAlways asleep animal ∧ ¬NotAlways cat animal := by
  refine ⟨fun _ _ h => Bool.false_ne_true (h false),
    ⟨⟨false, false, rfl⟩, fun _ _ => ⟨true, rfl⟩⟩, ?_, ?_⟩
  · exact fun h => h false ⟨true, rfl⟩ (fun _ => trivial)
  · exact fun h => h false ⟨false, rfl⟩ (fun _ => trivial)

/-- A prohibition on simultaneous predication converts directly. -/
theorem apart_converts {A B : History α τ} (h : Apart A B) : Apart B A :=
  fun x t bx ax => h x t ax bx

/-- A single time at which a C is B suffices to refute its being
always A, provided that A excludes B whenever A holds. -/
theorem qualified_cesare {A B C : History α τ}
    (major : Apart A B) (minor : OnceEach C B) : NotAlways C A := by
  intro x cx ax
  obtain ⟨t, bt⟩ := minor.2 x cx
  exact apart_converts major x t bt (ax t)

/-- The minor now requires simultaneity whenever its subject applies. -/
def EveryWhile (C B : History α τ) : Prop :=
  (∃ x, ever C x) ∧ ∀ x t, C x t → B x t

/-- The temporally qualified form of Cesare discussed by Chatti.
Conversion also permits the stronger conclusion when both premises
govern the same time as the description. -/
theorem while_cesare {A B C : History α τ}
    (minor : EveryWhile C B) (major : Apart A B) : Apart C A :=
  fun x t cx => apart_converts major x t (minor.2 x t cx)

/-- A sample is white at the first time and black at the second.
Even a stronger major leaves room for the sample to be black sometimes. -/
theorem painted_sample :
    let black := fun (_ : Unit) (t : Bool) => t = true
    let white := fun (_ : Unit) (t : Bool) => t = false
    let sample := fun (_ : Unit) (_ : Bool) => True
    Apart black white ∧ OnceEach sample white ∧
      NotAlways sample black ∧ ¬EveryWhile sample white ∧ ¬Apart sample black := by
  intro black white sample
  have major : Apart black white := fun _ _ b w => Bool.false_ne_true (w.symm.trans b)
  have minor : OnceEach sample white :=
    ⟨⟨(), false, trivial⟩, fun _ _ => ⟨false, rfl⟩⟩
  have overlap : ¬Apart sample black := fun h => h () true trivial rfl
  exact ⟨major, minor, qualified_cesare major minor,
    fun h => overlap (while_cesare h major), overlap⟩

end Avicenna
end Philosophy.Logic.Studies.Syllogisms
end
