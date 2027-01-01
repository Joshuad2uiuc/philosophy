module

public import Philosophy.Arguments.EssentialIndexical.Reconstruction

/-!
# Perry — The essential indexical

When does a shared reason for wanting the mess stopped license predicting another shopper’s own
inspection?
-/

@[expose] public section
namespace Philosophy.Arguments.EssentialIndexical

namespace Comparison

open Reconstruction

-- Worlds are indexed by the sole person whose move would succeed.
abbrev View := State Bool Bool
def mine (w c : Bool) := w = c
def own (e : View) := Holds e mine
def named (e : View) := ∃ a, About e (fun w => w = a)
def point (a b : Bool) : View := fun w c => w = a ∧ c = b
def openName : View := mine
abbrev Motive := View → Prop

theorem characterization (e : View) (h : own e) :
    named e ↔ ∃ a, ∀ w c, e w c → c = a := by
  constructor
  · rintro ⟨a,t⟩
    exact ⟨a,fun w c b => (h w c b).symm.trans (t w c b)⟩
  · rintro ⟨a,t⟩
    exact ⟨a,fun w c b => (h w c b).trans (t w c b)⟩

theorem transfer (a b : Bool) (d : a ≠ b) :
    (∀ p, About (point a a) p ↔ About (point a b) p) ∧
    named (point a a) ∧ named (point a b) ∧
    own (point a a) ∧ ¬ own (point a b) ∧
    point a a a a ∧ point a b a b := by
  refine ⟨(object_profile _ _).mpr ?_,⟨a,fun _ _ h => h.1⟩,⟨a,fun _ _ h => h.1⟩,
    fun _ _ h => h.1.trans h.2.symm,?_,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  · intro w
    exact ⟨fun ⟨_,h,_⟩ => ⟨b,h,rfl⟩,fun ⟨_,h,_⟩ => ⟨a,h,rfl⟩⟩
  · exact fun h => d (h a b ⟨rfl,rfl⟩)

def uniform (m : Motive) := ∀ e, Live e → own e → m e

theorem first_person :
    uniform own ∧ ¬ uniform named ∧ Live openName ∧ own openName ∧ ¬ named openName := by
  have live : Live openName := ⟨true,true,rfl⟩
  have held : own openName := fun _ _ h => h
  have no : ¬ named openName := by
    rintro ⟨a,h⟩
    have bad : true = false := (h true true rfl).trans (h false false rfl).symm
    contradiction
  exact ⟨fun _ _ => id,fun h => no (h openName live held), live,held,no⟩

structure Occasion where
  view : View
  actual : Bool
  agent : Bool
  willing : Bool
  room : Bool

def selfState (a : Occasion) := Live a.view ∧ own a.view
def ready (a : Occasion) := a.willing = true ∧ a.room = true
def normal (s : Bool) (a : Occasion) :=
  selfState a ∧ (s = true → a.room = true → a.willing = true)
def perform (m : Motive) (a : Occasion) := m a.view ∧ ready a
def works (m : Motive) (a : Occasion) := perform m a ∧ a.actual = a.agent
def error (a : Occasion) := selfState a ∧ a.actual ≠ a.agent
def wrong : Occasion := ⟨openName,true,false,true,true⟩
def known : Occasion := ⟨point false false,false,false,true,true⟩

theorem mistake :
    (∀ a, error a → own a.view) ∧ error wrong ∧ ¬ named wrong.view ∧
    (∀ m a, error a → ¬ works m a) ∧
    (∃ a, error a ∧ perform own a ∧ perform named a) := by
  exact ⟨fun _ h => h.1.2,⟨⟨first_person.2.2.1,first_person.2.2.2.1⟩,by decide⟩,
    first_person.2.2.2.2,fun _ _ h q => h.2 q.2,⟨{known with actual := true},
      ⟨⟨⟨false,false,rfl,rfl⟩,fun _ _ h => h.1.trans h.2.symm⟩,by decide⟩,
      ⟨fun _ _ h => h.1.trans h.2.symm,rfl,rfl⟩,⟨⟨false,fun _ _ h => h.1⟩,rfl,rfl⟩⟩⟩

-- No physical interference in a normal execution context.
def follows (s : Bool) (m : Motive) :=
  ∀ a, normal s a → a.room = true → perform m a
def equipped (m : Motive) := ∀ a, selfState a → ready a → perform m a

theorem execution (m : Motive) :
    (equipped m ↔ uniform m) ∧ (∀ s, follows s m ↔ s = true ∧ uniform m) ∧
    (∀ a, a.room = false → ¬ perform m a) ∧
    (∃ a, selfState a ∧ a.room = false) := by
  have h : selfState known := ⟨⟨false,false,rfl,rfl⟩,fun _ _ b => b.1.trans b.2.symm⟩
  refine ⟨⟨?_,?_⟩,?_,fun _ t p => Bool.false_ne_true (t.symm.trans p.2.2),
    ⟨{known with room := false},h,rfl⟩⟩
  · exact fun k e v q => (k ⟨e,false,false,true,true⟩ ⟨v,q⟩ ⟨rfl,rfl⟩).1
  · exact fun k a q v => ⟨k _ q.1 q.2,v⟩
  · intro s
    constructor
    · intro f
      refine ⟨?_,fun e v q =>
        (f ⟨e,false,false,true,true⟩ ⟨⟨v,q⟩,fun _ _ => rfl⟩ rfl).1⟩
      cases s
      · have bad : false = true := (f {known with willing := false}
          ⟨h,by simp⟩ rfl).2.1
        contradiction
      · rfl
    · rintro ⟨hs,k⟩ a ⟨q,v⟩ u
      exact ⟨k _ q.1 q.2,v hs u,u⟩

def anchored (a : Bool) (e : View) := About e (fun w => w = a)

theorem bridge (a : Bool) (e : View) (idKnown : ∀ w c, e w c → c = a) :
    anchored a e ↔ own e :=
  ⟨fun h w c v => (h w c v).trans (idKnown _ _ v).symm,
    fun h w c v => (h w c v).trans (idKnown _ _ v)⟩

theorem external (a b : Bool) (d : a ≠ b) :
    ¬ anchored b (point a b) ∧ anchored a (point a b) ∧ ¬ own (point a b) ∧
    ¬ uniform (anchored a) ∧ ¬ anchored a openName ∧ ¬ anchored a wrong.view := by
  have bad : ¬ anchored a openName := fun h => first_person.2.2.2.2 ⟨a,h⟩
  exact ⟨fun h => d (h a b ⟨rfl,rfl⟩),fun _ _ q => q.1,
    (transfer a b d).2.2.2.2.1,
    fun h => bad (h _ first_person.2.2.1 first_person.2.2.2.1),bad,bad⟩

theorem indexed (e : View) :
    own e ↔ ∃ f : Bool → Bool, About e (fun w => w = f w) ∧
      ∀ w c, e w c → c = f w := by
  constructor
  · exact fun h => ⟨id,fun _ _ _ => rfl,fun _ _ v => (h _ _ v).symm⟩
  · rintro ⟨_,h,k⟩ w c v
    exact (h w c v).trans (k _ _ v).symm

theorem no_carry :
    error wrong ∧ ready wrong ∧ normal false wrong ∧
    ¬ perform (anchored wrong.agent) wrong ∧
    (∀ a, a.room = false → ¬ perform (anchored a.agent) a) ∧
    (∀ a, error a → ¬ works (anchored a.agent) a) := by
  have e := mistake.2.1
  exact ⟨e,⟨rfl,rfl⟩,⟨e.1,by simp⟩,
    fun h => first_person.2.2.2.2 ⟨wrong.agent,h.1⟩,
    fun a => (execution _).2.2.1 a,fun a => mistake.2.2.2.1 _ a⟩

end Comparison

end Philosophy.Arguments.EssentialIndexical
end
