module

public import Philosophy.Arguments.Preemption.Reconstruction

/-!
# Lewis — Counterfactual causation and preemption

Does the first event count as an actual cause of this outcome?
-/

@[expose] public section
namespace Philosophy.Arguments.Preemption

namespace Comparison

open Reconstruction
structure Fork where
  response : Bool → Bool
  side : Bool → Bool → Bool
  finish : Bool → Bool → Bool → Bool
  named : Bool
  alerts : Bool := false

namespace Fork
variable (f : Fork)
def regular (c : Bool) := f.finish c (f.response c) (f.side c false)
def givenResponse (d : Bool) := f.finish true d (f.side true false)
def givenSide (s : Bool) := f.finish true (f.response true) s
def responseLink := f.response true = true ∧ f.response false = false
def sideLink := f.named = true ∧ f.side true false = true ∧ f.side false false = false
def viaResponse := f.responseLink ∧ f.givenResponse false = false
def viaSide := f.sideLink ∧ f.givenSide false = false
def ancestor := f.regular true = true ∧
  (f.regular false = false ∨ f.viaResponse ∨ f.viaSide)
inductive Node | start | middle | parallel | outcome
open Node
def edge : Node → Node → Prop
  | start, middle => f.responseLink
  | start, parallel => f.sideLink
  | start, outcome => f.regular true = true ∧ f.regular false = false
  | middle, outcome => f.regular true = true ∧ f.response true = true ∧ f.givenResponse false = false
  | parallel, outcome => f.regular true = true ∧ f.named = true ∧
      f.side true false = true ∧ f.givenSide false = false
  | _, _ => False

end Fork
open Fork Fork.Node
variable (f : Fork)
theorem paths : Chain f.edge start outcome ↔ f.ancestor := by
  constructor
  · intro h
    have aux : ∀ {a b}, Chain f.edge a b → a = start →
        match b with
        | start => False
        | middle => f.responseLink
        | parallel => f.sideLink
        | outcome => f.ancestor := by
      intro a b c
      induction c with
      | edge h =>
        rename_i a b
        rintro rfl
        cases b <;> simp [edge,ancestor] at * <;> grind
      | step _ h ih =>
        rename_i a b c
        intro aeq
        specialize ih aeq
        cases b <;> cases c <;> simp [edge,ancestor,viaResponse,viaSide] at * <;> grind
    exact aux h rfl
  rintro ⟨yes,e|⟨d,q⟩|⟨d,q⟩⟩
  · exact .edge ⟨yes,e⟩
  · exact .step (y := middle) (.edge d) ⟨yes,d.1,q⟩
  exact .step (y := parallel) (.edge d) ⟨yes,d.1,d.2.1,q⟩

namespace Fork
def realistic := ∃ trigger, f.side false trigger = f.side true false ∧
  (f.response false || (trigger && f.alerts)) = f.response false
def keepResponse := f.finish false (f.response true) (f.side false false)
def keepSide := f.finish false (f.response false) (f.side true false)
def active (strict : Bool) := f.regular true = true ∧
  (f.regular false = false ∨ f.keepResponse = false ∨
    f.named = true ∧ (strict = true → f.realistic) ∧ f.keepSide = false)
end Fork

inductive Reading | ancestry | represented | supported
open Reading
def credit : Reading → Fork → Prop
  | ancestry, f => f.ancestor
  | represented, f => f.active false
  | supported, f => f.active true

def race (liveBackup hold : Bool) : Fork where
  response := id
  side c suppressed := liveBackup && !c && !(hold && suppressed)
  finish _ d b := d || b
  named := liveBackup
def blocked : Fork where
  response _ := true
  side b _ := b && !true
  finish _ d b := d || b
  named := true
def rescue : Fork where
  response := id
  side _ _ := false
  finish _ d _ := d || !d
  named := false
def hiker (named device : Bool) : Fork where
  response := id
  side fall extra := fall || (device && extra)
  finish _ duck danger := duck || !danger
  named := named
theorem rival (v : Reading) (hold : Bool) :
    credit v (race true hold) ↔ v ≠ supported ∨ hold = true := by
  cases v <;> cases hold <;> simp [credit,Fork.ancestor,Fork.active,Fork.viaResponse,
    Fork.responseLink,Fork.regular,Fork.givenResponse,Fork.keepResponse,Fork.keepSide,
    Fork.realistic,race]
theorem leader (v : Reading) : credit v (race true true) :=
  (rival _ _).mpr (.inr rfl)
theorem inhibited (v : Reading) : ¬credit v blocked := by
  cases v <;> simp [credit,Fork.ancestor,Fork.active,Fork.viaResponse,Fork.viaSide,
    Fork.responseLink,Fork.sideLink,Fork.regular,Fork.keepResponse,Fork.keepSide,blocked]
theorem direct (v : Reading) : credit v (race false false) := by
  cases v <;> simp [credit,Fork.ancestor,Fork.active,Fork.regular,race]
theorem late (v : Reading) : ¬credit v rescue := by
  cases v <;> simp [credit,Fork.ancestor,Fork.active,Fork.viaResponse,Fork.viaSide,
    Fork.sideLink,Fork.regular,Fork.givenResponse,Fork.keepResponse,rescue]
theorem rock (n d : Bool) (v : Reading) :
    credit v (hiker n d) ↔ v = ancestry ∨ n = true ∧ (v = represented ∨ d = true) := by
  cases v <;> cases n <;> cases d <;> simp [credit,Fork.ancestor,Fork.active,Fork.viaResponse,
    Fork.responseLink,Fork.regular,Fork.givenResponse,Fork.keepResponse,Fork.keepSide,
    Fork.realistic,hiker]

def alarm : Fork := {hiker true true with alerts := true}
theorem trigger :
    (∃ t, alarm.side false t = alarm.side true false) ∧
    credit represented alarm ∧ ¬credit supported alarm ∧ credit ancestry alarm := by
  refine ⟨⟨true,rfl⟩,?_⟩
  simp [credit,Fork.ancestor,Fork.active,Fork.viaResponse,Fork.responseLink,Fork.regular,
    Fork.givenResponse,Fork.keepResponse,Fork.keepSide,Fork.realistic,hiker,alarm]
theorem separator (f : Fork) (e : f.regular true = true) (r : f.viaResponse)
    (stable : f.regular false = true) (safe : f.keepResponse = true) :
    credit ancestry f ∧
    (credit supported f ↔ f.named = true ∧ f.realistic ∧ f.keepSide = false) := by
  exact ⟨⟨e,.inr (.inl r)⟩,by simp [credit,Fork.active,stable,safe,e]⟩

theorem same_answers (n d : Bool) :
    (∀ c, (race true true).regular c = (hiker n d).regular c) ∧
    (∀ b, (race true true).givenResponse b = (hiker n d).givenResponse b) ∧
    (∀ c, (race true true).response c = (hiker n d).response c) := by
  refine ⟨fun c => ?_,fun b => ?_,fun _ => rfl⟩
  · cases c <;> cases d <;> rfl
  cases b <;> cases d <;> rfl

end Comparison

end Philosophy.Arguments.Preemption
end
