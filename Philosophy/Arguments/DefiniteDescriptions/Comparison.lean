module

public import Philosophy.Arguments.DefiniteDescriptions.Reconstruction

/-!
# Russell — Definite descriptions

When does a descriptive failure support a negative verdict about what is said?
-/

@[expose] public section
namespace Philosophy.Arguments.DefiniteDescriptions

namespace Comparison
open Reconstruction

-- Finite descriptions with two potential holders.
abbrev Profile := Bool → Bool
def applies (f : Profile) (x : Bool) := f x = true
def singleton (f : Profile) (x : Bool) := f x && !(f (!x))
def pred (f g : Profile) :=
  (singleton f true && g true) || (singleton f false && g false)

theorem single (f : Profile) (x : Bool) :
    singleton f x = true ↔ sole (applies f) x := by
  constructor
  · intro h
    simp [singleton] at h
    refine ⟨h.1,?_⟩
    intro y e
    have alt : y = x ∨ y = (!x) := by cases x <;> cases y <;> decide
    exact alt.resolve_right (fun q => by subst y; exact Bool.noConfusion (e.symm.trans h.2))
  · rintro ⟨a,b⟩
    have ne : (!x) ≠ x := by cases x <;> decide
    have n : f (!x) ≠ true := fun e => ne (b _ e)
    unfold applies at a
    simp [singleton,a,n]

theorem reading (f g : Profile) : pred f g = true ↔ theF (applies f) (applies g) := by
  simp only [pred,Bool.or_eq_true,Bool.and_eq_true,single]
  constructor
  · exact fun h => h.elim (fun e => ⟨true,e⟩) (fun e => ⟨false,e⟩)
  · rintro ⟨x,a,b⟩
    cases x
    · exact .inr ⟨a,b⟩
    · exact .inl ⟨a,b⟩

def negative (f g : Profile) := pred f (fun x => !(g x))
theorem inside (f g : Profile) :
    negative f g = true ↔ presuppose (applies f) (applies g) = some false := by
  rw [(partial_read _ _).2.1]
  unfold negative
  rw [reading]
  have eq : applies (fun x => !(g x)) = (fun x => ¬ applies g x) := by
    funext x
    simp [applies]
  rw [eq]

theorem contrast (f g : Profile) :
    ((!pred f g) = negative f g) ↔ unique (applies f) := by
  rw [Bool.eq_iff_iff,inside,(partial_read _ _).2.1,← negation_scopes (applies f) (applies g)]
  have h : (!pred f g) = true ↔ ¬ theF (applies f) (applies g) := by
    rw [← reading]; simp
  rw [h]

inductive Scope where | ordinary | external | predicate
inductive Approach where | quantified | gap | available | inspected
open Scope Approach
structure Scene where
  holder : Profile
  property : Profile
  believed : Bool := false
  observed : Bool := false
  -- Would the retained negative information allow candidate x and verdict b?
  retain : Bool → Bool → Bool := fun _ _ => true

def kings := [true,false]
def coherent (s : Scene) := kings.any (fun x => (s.retain x false || s.retain x true))
def rebuts (s : Scene) :=
  coherent s && kings.all (fun x => !(s.retain x true))
def project (s : Scene) (verified : Bool) :=
  negative s.holder s.property ||
    (!(pred s.holder s.property) && s.believed && (!verified || s.observed) && rebuts s)

def reject (a : Approach) (s : Scene) (k : Scope := ordinary) : Bool :=
  match k with
  | external => !(pred s.holder s.property)
  | predicate => negative s.holder s.property
  | ordinary => match a with
    | quantified => !(pred s.holder s.property)
    | gap => negative s.holder s.property
    | available => project s false
    | inspected => project s true

def oneKing (b : Bool) : Scene := ⟨id,fun _ => b,false,false,fun _ _ => true⟩
def vacant : Scene := {holder := fun _ => false,property := id}
def several : Scene := {holder := fun _ => true,property := id}
def closed : Scene := {vacant with property := fun _ => false,believed := true, observed := true,retain := fun _ b => !b}
def possible : Scene := {closed with observed := false}
def copied : Scene := {possible with retain := fun _ _ => false}

theorem local_cases (a : Approach) :
    reject a (oneKing false) = true ∧ reject a (oneKing true) = false ∧
    reject a vacant external = true ∧ reject a vacant predicate = false ∧
    reject a several external = true := by cases a <;> decide

theorem initial :
    reject quantified vacant = true ∧ reject quantified closed = true ∧
    reject quantified possible = true ∧ reject quantified copied = true ∧
    reject gap vacant = false ∧ reject gap closed = false ∧
    reject gap possible = false ∧ reject gap copied = false := by decide

def permitted (s : Scene) (x b : Bool) := !coherent s || s.retain x b

theorem evidence (s : Scene) : rebuts s = true ↔
    (∃ x, permitted s x false = true) ∧ ∀ x, permitted s x true = false := by
  have possibilities : ∀ x : Bool, x = true ∨ x = false := by decide
  simp [rebuts,permitted,coherent,kings]
  grind

theorem unique_agreement (f g : Profile) (u : unique (applies f)) :
    ∀ s, s.holder = f → s.property = g → ∀ a b, reject a s = reject b s := by
  intro s e d a b
  have h := (contrast f g).mpr u
  cases a <;> cases b <;>
    simp [reject,project,e,d,← h] <;> cases pred f g <;> simp

theorem revision :
    reject available vacant = false ∧ reject available closed = true ∧
    reject available possible = true ∧ reject available copied = false ∧
    reject inspected vacant = false ∧ reject inspected closed = true ∧
    reject inspected possible = false ∧ reject inspected copied = false := by decide

theorem gap_cost (s : Scene) :
    (reject available s = true ∧ reject inspected s = false) ↔
    (¬ unique (applies s.holder)) ∧ s.believed = true ∧
      s.observed = false ∧ rebuts s = true := by
  rw [← contrast _ s.property]
  have d : pred s.holder s.property = true → negative s.holder s.property = false := by
    intro yes
    have u : unique (applies s.holder) := by
      obtain ⟨x,h,_⟩ := (reading _ _).mp yes
      exact ⟨x,h⟩
    rw [← (contrast _ _).mpr u,yes]
    rfl
  simp only [reject,project]
  grind

-- Records concern a site or a vacancy. Reconstruct what the observer
-- could establish after a unique holder is supplied.
structure Visit where
  person : Option Bool
  attends : Profile
def stateVisit (v : Visit) := v.person.any (fun x => v.attends x)
def noVisitors (v : Visit) := !(v.attends true || v.attends false)
def noOfficial (v : Visit) := !stateVisit v
def vacancy (v : Visit) := v.person.isNone
def compatible (fact : Visit → Bool) (x b : Bool) :=
  ∃ v, v.person = some x ∧ v.attends x = b ∧ fact v = true

theorem records (x b : Bool) :
    (compatible noVisitors x b ↔ closed.retain x b = true) ∧
    (compatible noOfficial x b ↔ possible.retain x b = true) ∧
    (compatible vacancy x b ↔ copied.retain x b = true) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨v,_,e,t⟩
    simp [noVisitors] at t
    cases x <;> cases b <;> simp_all [closed]
  · intro u
    simp [closed] at u
    exact ⟨⟨some x,fun _ => false⟩,rfl,u.symm,rfl⟩
  · rintro ⟨v,h,e,t⟩
    simpa [noOfficial,stateVisit,h,e,possible,closed] using t
  · intro u
    exact ⟨⟨some x,fun _ => b⟩,rfl,rfl,u⟩
  · rintro ⟨v,h,_,t⟩
    simp [vacancy,h] at t
  · intro u
    cases u

theorem witnesses :
    (∃ v : Visit, v.person = none ∧ noVisitors v = true ∧ noOfficial v = true ∧ vacancy v = true) ∧
    (∀ x, compatible noVisitors x false ∧ compatible noOfficial x false) ∧
    (∀ x b, permitted copied x b = true ∧ permitted vacant x b = true) ∧
    reject available {possible with believed := false} = false ∧
    reject available {possible with retain := fun x b => !x || !b} = false :=
  ⟨⟨⟨none,fun _ => false⟩,rfl,rfl,rfl,rfl⟩,fun x =>
    ⟨((records x false).1).mpr rfl,((records x false).2.1).mpr rfl⟩,
    fun _ _ => ⟨rfl,rfl⟩,rfl,rfl⟩

-- The public believes the same negative proposition. What would a
-- particular inquiry reveal? The device itself may supply extra information.
inductive Device where | visitors | binary | detail | incomplete | throne
open Device
def readout (d : Device) (v : Visit) : Nat :=
  match d with
  | throne => if vacancy v then 2 else 0
  | visitors => if noVisitors v then 0 else 1
  | binary => if stateVisit v then 1 else 0
  | detail => if vacancy v then 2 else if stateVisit v then 1 else 0
  | incomplete => if v.person == some true && stateVisit v then 1 else 0

def now : Visit := ⟨none,fun _ => false⟩
def repaired (x b : Bool) : Visit := ⟨some x,fun y => (y == x) && b⟩
def inquire (d : Device) (seen : Bool) : Scene :=
  {vacant with property := now.attends,believed := noOfficial now,observed := seen, retain := fun x b => readout d (repaired x b) == readout d now}

theorem inquiry (x b : Bool) :
    (inquire binary false).retain x b = (!b) ∧
    (inquire detail false).retain x b = false ∧
    (inquire incomplete false).retain x b = (!(x && b)) ∧
    (inquire throne false).retain x b = false ∧
    (inquire visitors true).retain x b = (!b) := by cases x <;> cases b <;> decide

theorem accurate (v : Visit) :
    (readout binary v = 1 ↔ stateVisit v = true) ∧
    (readout detail v = 1 ↔ stateVisit v = true) ∧
    (readout detail v = 2 ↔ v.person = none) := by
  rcases v with ⟨_|x,g⟩
  · simp [readout,vacancy,stateVisit]
  · cases h : g x <;> simp [readout,vacancy,stateVisit,h]

theorem same_belief :
    (inquire binary false).believed = true ∧
    (inquire detail false).believed = true ∧
    (inquire incomplete false).believed = true ∧
    reject available (inquire binary false) = true ∧
    reject available (inquire detail false) = false ∧
    reject available (inquire incomplete false) = false ∧
    coherent (inquire incomplete false) = true ∧
    reject inspected (inquire binary false) = false ∧
    reject inspected (inquire binary true) = true := by decide

theorem replay :
    reject available (oneKing false) = true ∧ reject available (oneKing true) = false ∧
    reject available vacant = false ∧ reject available vacant external = true ∧
    reject available vacant predicate = false ∧ reject available several external = true ∧
    reject available (inquire visitors true) = true ∧
    reject available (inquire binary false) = true ∧
    reject available (inquire throne false) = false := by decide

end Comparison

end Philosophy.Arguments.DefiniteDescriptions
end
