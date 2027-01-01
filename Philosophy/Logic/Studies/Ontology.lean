module

public import Init

/-!
# What does a theory require in its domain?

Thomas Hofweber, *Logic and Ontology*, SEP §4.1, and W. V. Quine,
*On What There Is* (1948), pp. 29–32. We test one objectual reading
of commitment by varying models of a theory. Predicates in Lean describe
these models. Only values of object variables count for this test.
Requiring a theory to have a model excludes vacuous commitments.

The red house and sunset adapt Quine's example. The two accounts of how
red things bear attributes are proposed additions. A separate comparison
asks when quantification over true instances covers an objectual domain.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Ontology

/-- All predicates concern objects of one domain. An attribute has to
occupy a place in that domain to count as an object of the theory. -/
structure Model where
  Object : Type
  house : Object → Prop
  sunset : Object → Prop
  red : Object → Prop
  redness : Object → Prop
  bears : Object → Object → Prop

abbrev Theory := Model → Prop
abbrev Kind := (m : Model) → m.Object → Prop

def Commits (theory : Theory) (kind : Kind) : Prop :=
  (∃ m, theory m) ∧ ∀ m, theory m → ∃ x, kind m x

def Observations (m : Model) : Prop :=
  ∃ h s, h ≠ s ∧ m.house h ∧ m.sunset s ∧ m.red h ∧ m.red s

/-- A domain occupied entirely by two red particulars. -/
def particulars : Model where
  Object := Bool
  house x := x = false
  sunset x := x = true
  red _ := True
  redness _ := False
  bears _ _ := False

theorem red_objects :
    Commits Observations Model.red ∧ ¬Commits Observations Model.redness := by
  have obs : Observations particulars :=
    ⟨false,true,Bool.false_ne_true,rfl,rfl,trivial,trivial⟩
  refine ⟨⟨⟨_,obs⟩,?_⟩,?_⟩
  · rintro m ⟨h,_,_,_,_,r,_⟩
    exact ⟨h,r⟩
  intro h
  obtain ⟨_,impossible⟩ := h.2 particulars obs
  exact impossible

/-- A new postulate analyzes predication as bearing some redness attribute. -/
def Represented (m : Model) : Prop :=
  Observations m ∧ ∀ x, m.red x ↔ ∃ a, m.redness a ∧ m.bears x a

def Shared (m : Model) (a : m.Object) : Prop :=
  m.redness a ∧ ∀ x, m.red x → m.bears x a

def Unique (m : Model) : Prop :=
  ∀ a b, m.redness a → m.redness b → a = b

namespace Colors

inductive Entity where
  | building
  | sky
  | shade (index : Bool)
open Entity

/-- Change only whether the sunset has its own attribute. A shade
counts as a redness attribute exactly when one of the objects bears it. -/
def scene (separate : Bool) : Model where
  Object := Entity
  house x := x = building
  sunset x := x = sky
  red x := x = building ∨ x = sky
  redness a := a = shade false ∨ a = shade separate
  bears x a := (x = building ∧ a = shade false) ∨ (x = sky ∧ a = shade separate)

theorem represented (separate : Bool) : Represented (scene separate) := by
  have distinct : building ≠ sky := fun h => Entity.noConfusion h
  refine ⟨⟨building,sky,distinct,rfl,rfl,.inl rfl,.inr rfl⟩,?_⟩
  intro x
  constructor
  · rintro (rfl|rfl)
    · exact ⟨shade false,.inl rfl,.inl ⟨rfl,rfl⟩⟩
    exact ⟨shade separate,.inr rfl,.inr ⟨rfl,rfl⟩⟩
  rintro ⟨_,_,⟨h,_⟩|⟨h,_⟩⟩
  · exact .inl h
  exact .inr h

/-- A sufficient extra assumption for sharing, with a model to show
that the strengthened theory can be true. -/
theorem one_attribute :
    Commits (fun m => Represented m ∧ Unique m) Shared := by
  refine ⟨⟨scene false,represented false,?_⟩,?_⟩
  · simp [Unique,scene]
  rintro m ⟨repr,only⟩
  obtain ⟨x,_,_,_,_,red,_⟩ := repr.1
  obtain ⟨a,k,_⟩ := (repr.2 x).mp red
  refine ⟨a,k,?_⟩
  intro y r
  obtain ⟨b,t,p⟩ := (repr.2 y).mp r
  exact only b a t k ▸ p

/-- Each red object may have its own attribute. Swapping the order of
the two quantifiers would require one attribute common to both objects. -/
theorem separate_attributes :
    Commits Represented Model.redness ∧ ¬Commits Represented Shared ∧
    Commits (fun m => Represented m ∧ Unique m) Shared := by
  refine ⟨⟨⟨_,represented true⟩,?_⟩,?_,one_attribute⟩
  · intro m h
    obtain ⟨x,_,_,_,_,red,_⟩ := h.1
    obtain ⟨a,k,_⟩ := (h.2 x).mp red
    exact ⟨a,k⟩
  intro h
  obtain ⟨a,_,covers⟩ := h.2 _ (represented true)
  have first := covers building (.inl rfl)
  have second := covers sky (.inr rfl)
  simp [scene] at first second
  exact Bool.noConfusion (Entity.shade.inj (first.symm.trans second))

end Colors

namespace Quantifiers
variable {D T : Type}

/-- The first quantifier ranges over objects. The second checks truth
of a sentence obtained by substituting a term from the given stock. -/
def Objectual (property : D → Prop) : Prop := ∃ x, property x
def Substitutional (sentence : T → Prop) : Prop := ∃ t, sentence t

/-- Here only, assume each term denotes and its instance reports
the property of its denotation. The tests then agree for every
property exactly when every object has a name. -/
theorem coverage_iff (name : T → D) :
    (∀ (property : D → Prop) (sentence : T → Prop),
      (∀ t, sentence t ↔ property (name t)) →
      (Objectual property ↔ Substitutional sentence)) ↔
    ∀ x, ∃ t, name t = x := by
  constructor
  · intro agree x
    exact (agree (fun y => y = x) (fun t => name t = x)
      (fun _ => Iff.rfl)).mp ⟨x,rfl⟩
  intro covers property sentence faithful
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨t,rfl⟩ := covers x
    exact ⟨t,(faithful t).mpr h⟩
  rintro ⟨t,h⟩
  exact ⟨name t,(faithful t).mp h⟩

def between (n : Nat) := 6 < n ∧ n < 8

/-- Keep the natural numbers and truth of each available instance
fixed, but restrict names to even numerals. -/
theorem missing_seven :
    Objectual between ∧ ¬Substitutional (fun t => between (2*t)) ∧
      Substitutional (fun t => between t) := by
  refine ⟨⟨7,by decide,by decide⟩,?_,⟨7,by decide,by decide⟩⟩
  rintro ⟨t,h⟩
  unfold between at h
  omega

end Quantifiers
end Philosophy.Logic.Studies.Ontology
end
