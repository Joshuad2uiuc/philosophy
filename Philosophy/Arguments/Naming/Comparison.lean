module

public import Philosophy.Arguments.Naming.Reconstruction

/-!
# Kripke — Names and descriptions

Can a description replace Aristotle for the inference at issue?
-/

@[expose] public section
namespace Philosophy.Arguments.Naming

namespace Comparison

open Reconstruction

-- Context and world each vary over two points. Both people exist.
def anyone (_ _ : Bool) := True
def tests (_ : Nat) : Term Bool Bool := anyone
def relation (f : Bool → Bool) : Term Bool Bool := fun w x => x = f w

theorem profile (c a : Bool) (f : Bool → Bool) :
    Equivalent anyone anyone tests c (name anyone a) (description (relation f)) ↔
      ∀ w, f w = a := by
  constructor
  · intro eq w
    have path : Path anyone c w := .next .here True.intro
    have h := (modal_criterion _ _ _ (description_single _) _ _).mp eq w path (f w)
    exact (h.mpr ⟨rfl,fun _ hx => hx⟩).2
  · intro h
    apply replacement
    intro w _ x
    constructor
    · rintro ⟨_,rfl⟩
      exact ⟨(h w).symm,fun _ hx => Eq.trans hx (h w)⟩
    · intro got
      exact ⟨True.intro,Eq.trans got.1 (h w)⟩

structure Setting where
  nameAt : Bool → Bool
  teacher : Bool → Bool
  rigid : Bool
  first : Bool
  vary : Bool

def evaluated (s : Setting) (reset c w : Bool) :=
  s.teacher (if s.rigid then (if reset then c else s.first) else w)
def licensed (s : Setting) (c : Bool) := s.vary = true ∨ c = s.first

def Modal (reset : Bool) (s : Setting) :=
  ∀ c, licensed s c → Equivalent anyone anyone tests c (name anyone (s.nameAt c))
    (description (relation (evaluated s reset c)))

theorem index (s : Setting) (reset : Bool) :
    Modal reset s ↔ ∀ c, licensed s c → ∀ w, evaluated s reset c w = s.nameAt c := by
  simp only [Modal,profile]

theorem anchored (s : Setting) (rig : s.rigid = true) :
    Modal true s ↔ ∀ c, licensed s c → s.teacher c = s.nameAt c := by
  simp [index,evaluated,rig]

theorem stanley (c : Bool) (f : Bool → Bool) (w : Bool) :
    Equivalent anyone anyone tests w (name anyone (f c)) (actualized anyone (relation f) c) :=
  rigidified anyone anyone tests (role := relation f) (a := f c) (c := c) ⟨rfl,fun _ h => h⟩ _

def inherited (rotate actual first many : Bool) : Setting :=
  ⟨fun _ => true,if rotate then id else fun _ => true,actual,first,many⟩
def infant := inherited true false true false
def actual := inherited true true true false
def steady := inherited false false true false
def wrong := inherited true true false false
def tokens := inherited true true true true
def renew : Setting := ⟨id,id,true,true,true⟩

theorem local_use (r : Bool) :
    ¬ Modal r infant ∧ Modal r actual ∧ Modal r steady ∧ ¬ Modal r wrong := by
  cases r <;> simp only [index] <;> unfold licensed <;> decide

theorem preserve :
    Modal false tokens ∧ ¬ Modal false renew := by
  simp only [index]
  unfold licensed
  decide

theorem refresh :
    ¬ Modal true tokens ∧ Modal true renew := by
  simp only [index]
  unfold licensed
  decide

-- Belief is evaluated at a different circumstance with the original
-- actual state still fixed in the description.
structure Agent where
  atWorld : Bool
  contact : Bool → Prop
  teacherOpen : Bool → Bool → Prop
  philosopher : Bool → Prop

def ViaName (s : Setting) (u : Agent) := u.philosopher (s.nameAt s.first)

def ViaTeacher (strict : Bool) (s : Setting) (u : Agent) :=
  if strict then
    u.contact s.first ∧ (∃ x, u.teacherOpen s.first x) ∧
    ∀ x, u.teacherOpen s.first x → u.philosopher x
  else u.philosopher (s.teacher s.first)

def Carry (reset strict : Bool) (s : Setting) (u : Agent) :=
  Modal reset s ∧ (ViaName s u → ViaTeacher strict s u)

theorem coarse (s : Setting) (rig : s.rigid = true) (reset : Bool) (u : Agent) :
    Carry reset false s u ↔ Modal reset s := by
  refine ⟨And.left,fun m => ⟨m,?_⟩⟩
  have e := (index _ _).mp m s.first (Or.inr rfl) u.atWorld
  cases reset <;> simp [evaluated,rig] at e <;> simp [ViaName,ViaTeacher,e]

def observer (seen openQuestion : Bool) : Agent :=
  ⟨false,fun w => w = false ∨ seen = true,
   fun w x => openQuestion = true ∨ x = w, fun x => x = true⟩

theorem hearing (r : Bool) :
    Carry r false actual (observer false true) ∧
    Carry r false actual (observer true false) := by
  simp only [coarse actual rfl]
  exact ⟨(local_use r).2.1,(local_use r).2.1⟩

theorem qualification (r seen openQuestion : Bool) :
    Carry r true actual (observer seen openQuestion) ↔
    seen = true ∧ openQuestion = false := by
  have m := (local_use r).2.1
  simp only [Carry,m,true_and]
  simp [ViaName,ViaTeacher,observer,actual,inherited]

theorem belief :
    ViaName actual (observer false true) ∧
    ¬ Carry true true actual (observer false true) ∧
    Carry true true actual (observer true false) ∧
    ¬ Carry true true actual (observer true true) := by
  simp only [qualification]
  simp [ViaName,actual,inherited,observer]

end Comparison

end Philosophy.Arguments.Naming
end
