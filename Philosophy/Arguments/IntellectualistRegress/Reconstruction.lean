module

public import Std

/-!
# Ryle — The intellectualist regress

If a known rule guides an intelligent action, must the agent first think intelligently about
that rule?
-/

@[expose] public section
namespace Philosophy.Arguments.IntellectualistRegress

namespace Reconstruction

/- An operation may be deliberative or practical. A standing state
of knowing a maxim is distinct from an occurrence of considering it. -/
structure Practice (A P : Type) where
  before : A → A → Prop
  intelligent : A → Prop
  knows : P → Prop
  apt : P → A → Prop
  uses : P → A → Prop
  considers : A → P → Prop
  steers : A → A → Prop

variable {A P : Type}

namespace Practice
variable (s : Practice A P)

def Applied (p : P) (a : A) := s.knows p ∧ s.apt p a ∧ s.uses p a
def Reflection (r : A) (p : P) (a : A) :=
  s.before r a ∧ s.considers r p ∧ s.steers r a

-- Factor the legend into the role of knowledge, the requirement of a
-- prior performance and the intelligent selection of an apt maxim.
def Intellectual := ∀ a, s.intelligent a → ∃ p, s.Applied p a
def Explicit := ∀ a, s.intelligent a → ∀ p, s.Applied p a → ∃ r, s.Reflection r p a
def Selection := ∀ a, s.intelligent a → ∀ p, s.Applied p a →
  ∀ r, s.Reflection r p a → s.intelligent r

-- A weaker demand only requires one intelligent guide per intelligent act.
def Guide (r a : A) :=
  s.intelligent r ∧ ∃ p, s.Applied p a ∧ s.Reflection r p a
def Legend := ∀ a, s.intelligent a → ∃ r, s.Guide r a

theorem bridges (k : s.Intellectual) (e : s.Explicit) (c : s.Selection) :
    s.Legend := by
  intro a ia
  obtain ⟨p,hp⟩ := k a ia
  obtain ⟨r,hr⟩ := e a ia p hp
  exact ⟨r,c a ia p hp r hr,p,hp,hr⟩

theorem earlier {r a : A} (h : s.Guide r a) : s.before r a := by
  obtain ⟨_,_,_,h,_⟩ := h
  exact h

inductive Chain : Nat → A → A → Prop where
  | base (a : A) : Chain 0 a a
  | step {n : Nat} {x y z : A} : s.Guide y z → Chain n x y → Chain (n+1) x z

theorem arbitrary_depth (h : s.Legend) {a : A} (ia : s.intelligent a) (n : Nat) :
    ∃ x, s.Chain n x a ∧ s.intelligent x := by
  induction n generalizing a with
  | zero => exact ⟨a,.base a,ia⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := h a ia
    obtain ⟨x,path,hx⟩ := ih hr.1
    exact ⟨x,.step hr path,hx⟩

theorem prepend_guide {n : Nat} {x y z : A} (h : s.Guide x y) (path : s.Chain n y z) :
    s.Chain (n+1) x z := by
  induction path with
  | base => exact .step h (.base _)
  | step g _ ih => exact .step g (ih h)

-- Well-foundedness rules out a return to the same performance.
-- Rotate a supposed loop once to obtain a loop at its predecessor.
theorem distinct_ends {n : Nat} {x y : A} (path : s.Chain (n+1) x y)
    (acc : Acc s.before y) : x ≠ y := by
  rintro rfl
  induction acc generalizing n with
  | intro a _ ih =>
    cases path with
    | step h rest => exact ih _ (s.earlier h) (s.prepend_guide h rest)

-- A local result. Only predecessors of this one performance matter.
theorem stopping_point {a : A} (ia : s.intelligent a) (acc : Acc s.before a) :
    ∃ n x, s.Chain n x a ∧ s.intelligent x ∧ ¬ ∃ r, s.Guide r x := by
  induction acc with
  | intro a _ ih =>
    by_cases h : ∃ r, s.Guide r a
    · obtain ⟨r,hr⟩ := h
      obtain ⟨n,x,trace,ix,stop⟩ := ih r (s.earlier hr) hr.1
      exact ⟨n+1,x,.step hr trace,ix,stop⟩
    · exact ⟨0,a,.base a,ia,h⟩

theorem regress {a : A} (ia : s.intelligent a) (acc : Acc s.before a) :
    ¬ s.Legend := by
  intro legend
  obtain ⟨_,x,_,ix,stop⟩ := s.stopping_point ia acc
  exact stop (legend x ix)

theorem exact_failure {a : A} (ia : s.intelligent a) (acc : Acc s.before a)
    (k : s.Intellectual) :
    ∃ n x p, s.Chain n x a ∧ s.intelligent x ∧ s.Applied p x ∧
      ∀ r, s.Reflection r p x → ¬ s.intelligent r := by
  obtain ⟨n,x,trace,ix,stop⟩ := s.stopping_point ia acc
  obtain ⟨p,hp⟩ := k x ix
  exact ⟨n,x,p,trace,ix,hp,fun r h ir => stop ⟨r,ir,p,hp,h⟩⟩

theorem clock_bound (clock : A → Nat)
    (time : ∀ x y, s.before x y → clock x < clock y)
    {n : Nat} {x y : A} (path : s.Chain n x y) : clock x + n ≤ clock y := by
  induction path with
  | base x => exact Nat.le_refl _
  | step h _ ih =>
    have lt := time _ _ (s.earlier h)
    omega

end Practice

-- Reversed natural order. The operation at n+1 intelligently considers
-- the maxim for n. No reflexive step or cycle is needed.
def endless : Practice Nat Nat where
  before := fun x y => y < x
  intelligent := fun _ => True
  knows := fun _ => True
  apt := fun p a => p = a
  uses := fun p a => p = a
  considers := fun r p => r = p+1
  steers := fun r a => r = a+1

theorem endless_model :
    endless.Intellectual ∧ endless.Explicit ∧ endless.Selection ∧
    endless.Legend ∧ ¬ Acc endless.before 0 ∧
    (∀ x, ¬ endless.before x x) ∧
    (∀ x y z, endless.before x y → endless.before y z → endless.before x z) := by
  have k : endless.Intellectual := fun a _ => ⟨a,True.intro,rfl,rfl⟩
  have e : endless.Explicit := by
    rintro a _ p ⟨_,eq,_⟩
    change p = a at eq
    subst p
    exact ⟨a+1,Nat.lt_succ_self _,rfl,rfl⟩
  have c : endless.Selection := fun _ _ _ _ _ _ => True.intro
  have h := endless.bridges k e c
  exact ⟨k,e,c,h,fun acc => endless.regress (a := 0) True.intro acc h,
    fun _ => Nat.lt_irrefl _,fun _ _ _ l r => Nat.lt_trans r l⟩
-- Practical and merely verbal command of the same door rule.
inductive Direction where
  | push | pull
  deriving DecidableEq
inductive Operation where
  | trigger | opening
  deriving DecidableEq
inductive Presentation where
  | practical | verbal
  deriving DecidableEq
open Operation Direction Presentation

abbrev Maxim := Direction → Direction
def rule : Maxim := id
def response (m : Presentation) (d : Direction) : Direction :=
  match m with
  | practical => rule d
  | verbal => push

def competence (m : Presentation) := ∀ d, response m d = d
def earlierDoor (x y : Operation) := x = trigger ∧ y = opening

def door (m : Presentation) (recite : Bool) : Practice Operation Maxim where
  before := earlierDoor
  intelligent := fun a => a = opening ∧ competence m
  knows := fun p => p = rule
  apt := fun p a => a = opening ∧ ∀ d, p d = d
  uses := fun p a => a = opening ∧ m = practical ∧ p = rule
  considers := fun r p => recite = true ∧ r = trigger ∧ p = rule
  steers := fun r a => earlierDoor r a ∧ m = practical

theorem door_well_founded : WellFounded earlierDoor := by
  have first : Acc earlierDoor trigger := Acc.intro _ (fun _ h => by cases h.2)
  constructor
  intro a
  cases a
  · exact first
  · exact Acc.intro _ (fun x h => h.1.symm ▸ first)

theorem ordinary_knowledge (m : Presentation) (v : Bool) :
    (door m v).knows rule ∧ (door m v).Intellectual ∧
    (competence m ↔ (door m v).Applied rule opening) := by
  have iffMode : competence m ↔ m = practical := by
    cases m
    · exact ⟨fun _ => rfl, fun _ _ => rfl⟩
    · constructor
      · intro h
        cases (show push = pull from h pull)
      · intro h
        cases h
  have fit : (door m v).Applied rule opening ↔ m = practical :=
    ⟨fun h => h.2.2.2.1, fun eq => ⟨rfl,⟨rfl,fun _ => rfl⟩,rfl,eq,rfl⟩⟩
  refine ⟨rfl,?_,iffMode.trans fit.symm⟩
  rintro a ⟨rfl,c⟩
  exact ⟨rule,fit.mpr (iffMode.mp c)⟩

theorem automatic_model :
    (door practical false).intelligent opening ∧
    (door practical false).Intellectual ∧
    ¬ (door practical false).Explicit ∧
    (door practical false).Selection ∧
    ¬ (door practical false).Legend ∧
    (∀ p, (door practical false).knows p ↔ (door verbal false).knows p) ∧
    response practical push = response verbal push ∧
    ¬ (door verbal false).intelligent opening := by
  have ia : (door practical false).intelligent opening := ⟨rfl,fun _ => rfl⟩
  have k := (ordinary_knowledge practical false).2.1
  have no := (door practical false).regress ia (door_well_founded.apply opening)
  have c : (door practical false).Selection := by
    intro _ _ _ _ _ h
    cases h.2.1.1
  refine ⟨ia,k,fun e => no ((door practical false).bridges k e c),c,no,
    fun _ => Iff.rfl,rfl,?_⟩
  intro h
  cases (show push = pull from h.2 pull)

-- Even explicit recital can be a routine trigger.
theorem recital_model :
    (door practical true).intelligent opening ∧
    (door practical true).Intellectual ∧ (door practical true).Explicit ∧
    ¬ (door practical true).Selection ∧ ¬ (door practical true).Legend := by
  have ia : (door practical true).intelligent opening := ⟨rfl,fun _ => rfl⟩
  have k := (ordinary_knowledge practical true).2.1
  have no := (door practical true).regress ia (door_well_founded.apply opening)
  have e : (door practical true).Explicit := by
    rintro a ⟨rfl,_⟩ p ⟨eq,_,_⟩
    exact ⟨trigger,⟨rfl,rfl⟩,⟨rfl,rfl,eq⟩,⟨rfl,rfl⟩,rfl⟩
  exact ⟨ia,k,e,fun c => no ((door practical true).bridges k e c),no⟩

end Reconstruction

end Philosophy.Arguments.IntellectualistRegress
end
