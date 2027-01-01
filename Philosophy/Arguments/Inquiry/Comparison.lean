module

public import Philosophy.Arguments.Inquiry.Reconstruction

/-!
# Plato — Meno’s paradox of inquiry

The learner can recognize the displayed solution by a true judgment of his own despite
initially lacking knowledge.
-/

@[expose] public section
namespace Philosophy.Arguments.Inquiry

namespace Comparison

open Reconstruction

-- The good segment is first (true) in the current display, second after rotation.
-- check d a gives the learner's verdict on presenting a as the answer in d.
abbrev Check := Bool → Bool → Option Bool
structure Scene where
  said : Bool
  judges : Option Bool
  check : Check
  prior : Option Bool

def right : Check := fun d a => some (decide (a = d))
def absent : Check := fun _ _ => none

def opinion (s : Scene) := s.said = true ∧ s.judges = some true
def discriminates (s : Scene) (d : Bool) := ∀ a, s.check d a = right d a
def robust (s : Scene) := opinion s ∧ ∀ d, discriminates s d

def point (other : Bool → Option Bool) : Scene :=
  ⟨true,some true,fun d => if d then right d else other,none⟩
def repeatWords : Scene := ⟨true,none,absent,none⟩
def defer : Scene := ⟨true,some true,fun _ _ => some true,none⟩
def guess : Scene := ⟨true,some true,absent,none⟩
def limited := point (right true)
def fresh (past : Option Bool) : Scene := ⟨true,some true,right,past⟩

abbrev Reading := Scene → Prop

theorem first :
    (∀ o, opinion (point o)) ∧ ¬ opinion repeatWords ∧
    opinion defer ∧ opinion guess ∧ opinion limited := by
  simp [opinion,point,repeatWords,defer,guess,limited]

theorem second :
    (∃ o, ¬ robust (point o)) ∧ ¬ robust repeatWords ∧
    ¬ robust defer ∧ ¬ robust guess ∧ ¬ robust limited := by
  refine ⟨⟨right true,?_⟩,fun h => first.2.1 h.1,?_,?_,?_⟩
  · intro h
    have wrong := h.2 false true
    contradiction
  · intro h
    have wrong := h.2 true false
    contradiction
  · intro h
    have wrong := h.2 true true
    contradiction
  · intro h
    have wrong := h.2 false true
    contradiction

-- A uniform learner can answer the two-layout task without an answer key.
def task (s : Scene) : Problem Bool Bool Bool :=
  ⟨fun _ => True,id,fun d a => decide (s.check d a = some true)⟩

theorem robust_plan (s : Scene) (yes : robust s) : Inquiry (task s) := by
  constructor
  · rintro ⟨b,h⟩
    have bad : true = false := (h true True.intro).symm.trans (h false True.intro)
    contradiction
  · refine ⟨.ask true (.give true) (.give false), ?_⟩
    intro d _
    simp [task,run,yes.2 d true,right]

def localCheck (s : Scene) := opinion s ∧ discriminates s true

theorem revision :
    (∀ o, localCheck (point o)) ∧ ¬ localCheck repeatWords ∧
    ¬ localCheck defer ∧ ¬ localCheck guess ∧ localCheck limited := by
  have good : ∀ o, localCheck (point o) :=
    fun o => ⟨first.1 o,fun _ => rfl⟩
  refine ⟨good,fun h => first.2.1 h.1,?_,?_,good _⟩
  · intro h
    have wrong := h.2 false
    contradiction
  · intro h
    have wrong := h.2 true
    contradiction

theorem limits :
    localCheck limited ∧ ¬ Find (task limited) ∧
    ∃ o, robust (point o) ∧ Inquiry (task (point o)) := by
  have r : robust (point (right false)) := by
    refine ⟨first.1 _,?_⟩
    intro d a
    cases d <;> rfl
  exact ⟨revision.2.2.2.2,obstruction _ true false True.intro True.intro (fun _ => rfl)
    (by decide),right false,r,robust_plan _ r⟩

-- The same evidence for present recognition can have two histories.
def fits (R : Reading) := ∀ p, R (fresh p)

theorem all_fit : fits opinion ∧ fits robust ∧ fits localCheck :=
  ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨⟨rfl,rfl⟩,fun _ _ => rfl⟩,
    fun _ => ⟨⟨rfl,rfl⟩,fun _ => rfl⟩⟩

def Before (s : Scene) := s.prior = some true
def Latent (R : Reading) (s : Scene) := R s → Before s

theorem history (R : Reading) (h : fits R) :
    (∃ p, R (fresh p) ∧ ¬ Before (fresh p)) ∧
    (∃ p, R (fresh p) ∧ Before (fresh p)) ∧
    ∀ p, Latent R (fresh p) ↔ Before (fresh p) := by
  exact ⟨⟨none,h _,by unfold Before fresh; decide⟩, ⟨some true,h _,rfl⟩,
    fun p => ⟨fun a => a (h p),fun b _ => b⟩⟩

-- A later explanation records the learner's own decomposition by equal pieces.
structure Pieces where
  unit : Nat
  old : Nat
  enlarged : Nat

def decomposition (x : Pieces) :=
  0 < x.unit ∧ x.old = 2*x.unit ∧ x.enlarged = 4*x.unit

def retained (e : Bool → Option Pieces) :=
  ∀ d, ∃ x, e d = some x ∧ decomposition x

def explains (R : Reading) (s : Scene) (e : Bool → Option Pieces) :=
  R s ∧ retained e

theorem account (R : Reading) (h : fits R) (p : Option Bool) :
    explains R (fresh p) (fun _ => some ⟨2,4,8⟩) ∧
    ¬ explains R (fresh p) (fun _ => none) ∧
    ¬ explains R (fresh p) (fun _ => some ⟨3,4,8⟩) := by
  refine ⟨⟨h _,fun d => ⟨⟨2,4,8⟩,rfl,by unfold decomposition; decide⟩⟩,?_,?_⟩
  · intro hx
    obtain ⟨x,hx,_⟩ := hx.2 true
    contradiction
  · intro hx
    obtain ⟨x,hx,pieces⟩ := hx.2 true
    cases hx
    simp [decomposition] at pieces

theorem conclusion (R : Reading) (s : Scene) (e : Bool → Option Pieces)
    (h : explains R s e) (d : Bool) :
    ∃ x, e d = some x ∧ x.enlarged = 2*x.old := by
  obtain ⟨x,hx,_,a,b⟩ := h.2 d
  exact ⟨x,hx,by omega⟩

def inverted : Scene := ⟨true,some true,fun d a => some (decide (a ≠ d)),none⟩

theorem outsider :
    Inquiry (task inverted) ∧ opinion inverted ∧ ¬ localCheck inverted ∧
    ¬ Solves (task inverted) (.ask true (.give true) (.give false)) := by
  refine ⟨⟨?_,.ask true (.give false) (.give true),?_⟩,⟨rfl,rfl⟩,?_,?_⟩
  · rintro ⟨b,h⟩
    have bad : true = false := (h true True.intro).symm.trans (h false True.intro)
    contradiction
  · intro d _
    cases d <;> rfl
  · intro h
    have wrong := h.2 true
    contradiction
  · intro h
    have wrong := h true True.intro
    contradiction

end Comparison

end Philosophy.Arguments.Inquiry
end
