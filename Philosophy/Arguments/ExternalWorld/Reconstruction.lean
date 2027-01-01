module

public import Std

/-!
# Moore — Proof of an external world

Can pointing out two hands give someone a first reason to accept an external world?
-/

@[expose] public section
namespace Philosophy.Arguments.ExternalWorld

namespace Reconstruction

-- Logical alternatives at a fixed time. Objects can be tracked across alternatives.
structure Scene (W X M : Type) where
  present : W → X → Prop
  humanHand : X → Prop
  location : W → X → Bool
  experiences : W → M → Prop

variable {W X M : Type} (s : Scene W X M)

def here (w : W) (side : Bool) : Prop :=
  ∃ x, s.present w x ∧ s.humanHand x ∧ s.location w x = side
def gestures (w : W) : Prop := here s w false ∧ here s w true
def pair (p : X → Prop) : Prop := ∃ x y, x ≠ y ∧ p x ∧ p y
def twoHands (w : W) : Prop := pair (fun x => s.present w x ∧ s.humanHand x)
def independent (x : X) : Prop := ∃ v, s.present v x ∧ ∀ i, ¬s.experiences v i
def external (w : W) : Prop := pair (fun x => s.present w x ∧ independent s x)

theorem count_hands (w : W) (g : gestures s w) : twoHands s w := by
  obtain ⟨⟨x,hx,kx,lx⟩,⟨y,hy,ky,ly⟩⟩ := g
  refine ⟨x,y,?_,⟨hx,kx⟩,hy,ky⟩
  rintro rfl
  rw [lx] at ly
  contradiction

-- Can each mind be silent separately? Can two possibilities be combined
-- while keeping this object and retaining only experiences common to both?
def separately (x : X) : Prop := ∀ i, ∃ v, s.present v x ∧ ¬s.experiences v i
def combine (x : X) : Prop :=
  ∀ u v, s.present u x → s.present v x →
    ∃ w, s.present w x ∧ ∀ i, s.experiences w i → s.experiences u i ∧ s.experiences v i

theorem finite_silence {x : X} (real : ∃ w, s.present w x)
    (each : separately s x) (mix : combine s x) (people : List M) :
    ∃ v, s.present v x ∧ ∀ i ∈ people, ¬s.experiences v i := by
  induction people with
  | nil =>
    obtain ⟨w,h⟩ := real
    exact ⟨w,h,by simp⟩
  | cons i is ih =>
    obtain ⟨u,hu,silent⟩ := each i
    obtain ⟨v,hv,rest⟩ := ih
    obtain ⟨w,hw,both⟩ := mix u v hu hv
    refine ⟨w,hw,?_⟩
    intro j mem exp
    obtain ⟨left,right⟩ := both j exp
    rcases List.mem_cons.mp mem with rfl | tail
    · exact silent left
    · exact rest j tail right

theorem joint_iff {x : X} (real : ∃ w, s.present w x) (mix : combine s x)
    (people : List M) (all : ∀ i, i ∈ people) :
    independent s x ↔ separately s x := by
  constructor
  · rintro ⟨w,hw,free⟩ i
    exact ⟨w,hw,free i⟩
  · intro each
    obtain ⟨v,hv,free⟩ := finite_silence s real each mix people
    exact ⟨v,hv,fun i => free i (all i)⟩

theorem external_pair (people : List M) (all : ∀ i, i ∈ people)
    (each : ∀ x, s.humanHand x → separately s x)
    (mix : ∀ x, s.humanHand x → combine s x) (w : W) (h : twoHands s w) :
    external s w := by
  obtain ⟨x,y,hxy,⟨hx,kx⟩,hy,ky⟩ := h
  have ext (z : X) (real : s.present w z) (k : s.humanHand z) : independent s z :=
    (joint_iff s ⟨w,real⟩ (mix z k) people all).mpr (each z k)
  exact ⟨x,y,hxy,⟨hx,ext x hx kx⟩,hy,ext y hy ky⟩

-- Moore's three necessary tests. An information set must include the actual world.
abbrev Event (U : Type) := U → Prop
def entails (p q : Event W) : Prop := ∀ w, p w → q w
def know (u : W) (info p : Event W) : Prop := info u ∧ entails info p
def tests (u : W) (info p q : Event W) : Prop :=
  (∃ v, q v ∧ ¬p v) ∧ know u info p ∧ entails p q

theorem closure {u : W} {info p q : Event W}
    (k : know u info p) (pq : entails p q) : know u info q :=
  ⟨k.1,fun w hw => pq w (k.2 w hw)⟩

theorem moore (people : List M) (all : ∀ i, i ∈ people)
    (each : ∀ x, s.humanHand x → separately s x)
    (mix : ∀ x, s.humanHand x → combine s x)
    (other : ∃ v, twoHands s v ∧ ¬gestures s v)
    {u : W} {info : Event W} (k : know u info (gestures s)) :
    tests u info (gestures s) (twoHands s) ∧
    tests u info (gestures s) (external s) ∧ know u info (external s) := by
  have step := external_pair s people all each mix
  have proof : entails (gestures s) (external s) := fun w g => step w (count_hands s w g)
  obtain ⟨v,hv,ng⟩ := other
  exact ⟨⟨⟨v,hv,ng⟩,k,count_hands s⟩,⟨⟨v,step v hv,ng⟩,k,proof⟩,closure k proof⟩

-- Hold evidence fixed. Filtering the alternatives by the conclusion first can
-- change whether the premise is known. An excluded countercase measures the gap.
def presuppose (info q : Event W) : Event W := fun w => info w ∧ q w

theorem independent_evidence {u : W} {info p q : Event W} (pq : entails p q) :
    know u info p ↔ know u (presuppose info q) p ∧ ¬∃ v, info v ∧ ¬q v := by
  constructor
  · intro k
    have out := closure k pq
    exact ⟨⟨⟨k.1,out.2 u k.1⟩,fun v h => k.2 v h.1⟩,
      fun ⟨v,ev,nq⟩ => nq (out.2 v ev)⟩
  · rintro ⟨k,none⟩
    exact ⟨k.1.1,fun v h => k.2 v ⟨h,Classical.byContradiction fun nq => none ⟨v,h,nq⟩⟩⟩

-- Two experiences of hands can have different sources.
inductive Case where
  | display | elsewhere | illusion | phantom | silent
open Case

def sample : Scene Case Bool Unit where
  present w _ := w ≠ illusion ∧ w ≠ phantom
  humanHand _ := True
  location w x := match w with
    | elsewhere => false
    | _ => x
  experiences w _ := w ≠ silent
def looks (w : Case) : Prop := w = display ∨ w = illusion

theorem displayed : gestures sample display :=
  ⟨⟨false,(by simp [sample]),trivial,rfl⟩,⟨true,(by simp [sample]),trivial,rfl⟩⟩

theorem different : ∃ w, twoHands sample w ∧ ¬gestures sample w := by
  refine ⟨elsewhere,⟨false,true,by decide,?_,?_⟩,?_⟩
  · simp [sample]
  · simp [sample]
  · simp [gestures,here,sample]

theorem no_objects : ¬external sample illusion := by
  rintro ⟨_,_,_,⟨real,_⟩,_⟩
  exact real.1 rfl

theorem readily_silent (x : Bool) (_ : sample.humanHand x) : separately sample x ∧ combine sample x := by
  have free : sample.present silent x := by simp [sample]
  exact ⟨fun _ => ⟨silent,free,fun h => h rfl⟩,
    fun _ _ _ _ => ⟨silent,free,fun _ e => (e rfl).elim⟩⟩

theorem gap :
    tests display (presuppose looks (external sample)) (gestures sample) (twoHands sample) ∧
    know display (presuppose looks (external sample)) (external sample) ∧
    ¬know display looks (gestures sample) ∧ ¬know display looks (external sample) := by
  have each := fun x h => (readily_silent x h).1
  have mix := fun x h => (readily_silent x h).2
  have cover : ∀ i : Unit, i ∈ [()] := by simp
  have fact := external_pair sample [()] cover each mix display (count_hands sample _ displayed)
  have k : know display (presuppose looks (external sample)) (gestures sample) := by
    refine ⟨⟨Or.inl rfl,fact⟩,?_⟩
    rintro w ⟨rfl | rfl,q⟩
    · exact displayed
    · exact (no_objects q).elim
  obtain ⟨first,second,closed⟩ := moore sample [()] cover each mix different k
  have nk : ¬know display looks (external sample) :=
    fun yes => no_objects (yes.2 illusion (Or.inr rfl))
  exact ⟨first,closed,fun yes => nk (closure yes second.2.2),nk⟩

-- A second imperfect test. Neither test licenses even the conclusion alone.
def feels (w : Case) : Prop := w = display ∨ w = phantom
def checked (w : Case) : Prop := looks w ∧ feels w

theorem cross_check :
    ¬know display looks (external sample) ∧ ¬know display feels (external sample) ∧
    tests display checked (gestures sample) (twoHands sample) ∧
    tests display checked (gestures sample) (external sample) ∧
    know display checked (external sample) := by
  refine ⟨gap.2.2.2, ?_, ?_⟩
  · intro h
    obtain ⟨_,_,_,⟨real,_⟩,_⟩ := h.2 phantom (Or.inr rfl)
    exact real.2 rfl
  · apply moore sample [()] (by simp) (fun x h => (readily_silent x h).1)
      (fun x h => (readily_silent x h).2) different
    refine ⟨⟨Or.inl rfl, Or.inl rfl⟩, ?_⟩
    rintro w ⟨rfl | rfl, f⟩
    · exact displayed
    · simp [feels] at f

-- Two minds alternating. Each can be silent, yet some mind must be active.
def relay : Scene Bool Bool Bool where
  present _ _ := True
  humanHand _ := True
  location _ x := x
  experiences w i := w = i

theorem separate_only : gestures relay false ∧ (∀ x, separately relay x) ∧
    (∀ x, ¬combine relay x) ∧ ¬external relay false := by
  refine ⟨⟨⟨false,trivial,trivial,rfl⟩,⟨true,trivial,trivial,rfl⟩⟩,?_,?_,?_⟩
  · intro x i
    exact ⟨!i,trivial,by cases i <;> simp [relay]⟩
  · intro x ok
    obtain ⟨w,_,both⟩ := ok true false trivial trivial
    have impossible : true = false := (both w rfl).1.trans (both w rfl).2.symm
    contradiction
  · rintro ⟨_,_,_,⟨_,w,_,off⟩,_⟩
    exact off w rfl

-- Combining finitely many cases need not silence infinitely many minds.
def tail : Scene Nat Bool Nat where
  present _ _ := True
  humanHand _ := True
  location _ x := x
  experiences w i := w ≤ i

theorem infinite_relay : gestures tail 0 ∧ (∀ x, separately tail x ∧ combine tail x) ∧
    ¬external tail 0 := by
  refine ⟨⟨⟨false,trivial,trivial,rfl⟩,⟨true,trivial,trivial,rfl⟩⟩,?_,?_⟩
  · intro x
    constructor
    · exact fun i => ⟨i+1,trivial,Nat.not_succ_le_self i⟩
    · intro u v _ _
      exact ⟨max u v,trivial,fun _ e => ⟨Nat.le_trans (Nat.le_max_left u v) e,
        Nat.le_trans (Nat.le_max_right u v) e⟩⟩
  · rintro ⟨_,_,_,⟨_,w,_,off⟩,_⟩
    exact off w (Nat.le_refl _)

end Reconstruction

end Philosophy.Arguments.ExternalWorld
end
