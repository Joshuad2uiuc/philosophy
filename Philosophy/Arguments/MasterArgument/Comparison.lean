module

public import Philosophy.Arguments.MasterArgument.Reconstruction

/-!
# Berkeley — The Master Argument

When do these facts establish apprehension of the particular object, and which experience
follows?
-/

@[expose] public section
namespace Philosophy.Arguments.MasterArgument

namespace Comparison
open Reconstruction
inductive Mode where | thought | knows | senses | causes deriving DecidableEq
inductive Target where | tree | pain | kind deriving DecidableEq
inductive Agent where | author | visitor | patient | spirit deriving DecidableEq
open Mode Target Agent

structure Evidence where
  inside : Bool
  who : Agent
  what : Target
  how : Mode

-- Boolean argument requires passive sensation when true.
abbrev Reading := Bool → Evidence → Bool
def undivided : Reading := fun _ e => decide (e.how ≠ causes)
def passive : Reading := fun _ e => e.inside && decide (e.how = senses)
def typed : Reading := fun sensation e =>
  e.inside && (decide (e.how = senses) || (!sensation && decide (e.how ≠ causes)))
def supports (r : Reading) (es : List Evidence) (x : Target)
    (who : Option Agent := none) (sensation := false) :=
  es.any fun e => decide (e.what = x ∧ (who = none ∨ who = some e.who)) && r sensation e

def tests (r : Reading) :=
  let park := [Evidence.mk true spirit tree knows]
  let illness := [Evidence.mk true spirit pain knows,Evidence.mk true patient pain senses]
  [supports r [⟨false,author,tree,thought⟩] tree,
   supports r [⟨true,visitor,tree,senses⟩] tree,
   supports r park tree, supports r park tree (some spirit) true,
   supports r [⟨true,visitor,kind,knows⟩] pain (some visitor),
   supports r [⟨true,patient,pain,senses⟩] pain (some patient),
   supports r illness pain (some spirit),
   supports r (⟨true,spirit,pain,causes⟩::illness) pain (some spirit) true]
theorem any_thought : tests undivided =
    [true,true,true,true,false,true,true,true] := by decide
theorem sensation : tests passive =
    [false,true,false,false,false,true,false,false] := by decide
theorem distinction : tests typed =
    [false,true,true,false,false,true,true,false] := by decide

-- Every reported event may be extended by facts not yet reported.
def fits (r : Reading) (es : List Evidence) (x : Target) (a : Agent) (s : Bool) :=
  ∃ e ∈ es, e.what = x ∧ a = e.who ∧ r s e = true
def answers (r : Reading) (es : List Evidence) (x : Target) (who : Option Agent)
    (s : Bool) :=
  ∀ h : Agent → Prop, (∀ a, fits r es x a s → h a) →
    ∃ a, (who = none ∨ who = some a) ∧ h a
theorem exact (r : Reading) (es : List Evidence) (x : Target) (w : Option Agent) (s : Bool) :
    supports r es x w s = true ↔ answers r es x w s := by
  simp only [supports,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,p,⟨t,u⟩,v⟩ h k; exact ⟨_,u,k _ ⟨e,p,t,rfl,v⟩⟩
  · intro h
    obtain ⟨a,u,e,p,t,rfl,v⟩ := h (fun a => fits r es x a s) (fun _ => id)
    exact ⟨e,p,⟨t,u⟩,v⟩

variable {W M : Type}
def wide (m : Frame W M) (k : W → M → Prop) : Frame W M :=
  ⟨m.present,fun w a => m.attends w a ∨ k w a⟩
theorem needed (m : Frame W M) (k : W → M → Prop) :
    Ideal (wide m k) ↔ ∀ w, Alone m w → ∃ a, k w a := by
  constructor
  · intro h w alone
    obtain ⟨a,s|t⟩ := h w alone.1
    · exact (alone.2 ⟨a,s⟩).elim
    · exact ⟨a,t⟩
  · intro h w p
    by_cases a : Seen m w
    · obtain ⟨u,b⟩ := a; exact ⟨u,.inl b⟩
    · obtain ⟨u,b⟩ := h w ⟨p,a⟩; exact ⟨u,.inr b⟩
theorem park_return :
    NoDescription park (Sensory leaves) ∧ ¬Ideal park ∧
    Ideal (wide park (fun w _ => w = false)) ∧
    ¬ Ideal (wide park (fun w _ => w = true)) ∧
    Says explicit (Alone park) := by
  refine ⟨park_gap.1,park_gap.2.1,?_,?_,?_⟩
  · intro w _; exact ⟨(),by cases w <;> simp [wide,park]⟩
  · intro h; obtain ⟨a,p⟩ := h false trivial; simp [wide,park] at p
  · intro w hw; simp [explicit] at hw
    subst w; simp [Alone,Seen,park]

structure Heat (A E : Type) where
  grasps : A → E → Prop
  receives : A → E → Prop
  harmful : A → E → Prop
  sense : ∀ a e, receives a e → grasps a e
variable {A E : Type}
def suffers (h : Heat A E) (a : A) (e : E) :=
  h.receives a e ∧ h.harmful a e

theorem local_heat (h : Heat A E) (a : A)
    (intense : ∀ e, h.receives a e → h.harmful a e) :
    (fun e => h.receives a e) = suffers h a :=
  funext fun e => propext ⟨fun p => ⟨p,intense e p⟩,And.left⟩

def exampleHeat (passiveOther : Bool) : Heat Bool Unit :=
  ⟨fun _ _ => True,fun a _ => a = true ∨ passiveOther = true,
   fun a _ => a = true,fun _ _ _ => trivial⟩
theorem observers (other : Bool) :
    let h := exampleHeat other
    h.grasps true () ∧ h.grasps false () ∧
      (h.receives false () ↔ other = true) ∧ suffers h true () ∧
      ¬suffers h false () ∧ h.receives true = suffers h true := by
  exact ⟨trivial,trivial,by simp [exampleHeat],⟨.inl rfl,rfl⟩,
    fun q => Bool.noConfusion q.2,local_heat _ _ (fun _ _ => rfl)⟩

def situated : Reading := fun _ e => e.inside && decide (e.how ≠ causes)
theorem even_here : tests situated =
    [false,true,true,true,false,true,true,true] := by decide
theorem separate :
    supports typed [⟨true,spirit,pain,causes⟩] pain (some spirit) = false ∧
    supports typed [⟨true,spirit,pain,knows⟩] pain (some spirit) = true ∧
    supports typed [⟨true,patient,pain,senses⟩] pain (some patient) true = true := by decide
end Comparison

end Philosophy.Arguments.MasterArgument
end
