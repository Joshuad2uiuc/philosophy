module

public import Philosophy.Arguments.TwinEarth.Readings
public import Philosophy.Arguments.TwinEarth.Comparison

/-!
# Putnam — Twin Earth

Same chemical kind suffices within an established stock. One selected stock need not exhaust a
practice.
-/

@[expose] public section
namespace Philosophy.Arguments.TwinEarth

namespace Revision
open Comparison

def one (r : Rule) (u : Usage) (t : Token) := t.1 = r u
def home := trade true ⟨true,false⟩
def twin := trade false B
def sampleB : Token := (false,true)
def sampleA : Token := (true,true)
theorem single (r : Rule) (u v : Usage) :
    one r u = one r v ↔ r u = r v := by
  constructor
  · intro h
    have f : one r v (r u,false) := h ▸ (show one r u (r u,false) from rfl)
    exact f
  intro e
  unfold one
  rw [e]
theorem inherited :
    (¬one publicKind home sampleB ∧ one publicKind home ≠ one publicKind twin) ∧
    (one publicReport home sampleB ∧ one publicReport home = one publicReport twin) := by
  rw [Ne, single,single]
  exact ⟨⟨(by intro h; cases h),(by intro h; cases h)⟩,rfl,rfl⟩

structure Practice where
  standard : Usage
  additional : Token → Prop
def applies (u : Practice) (t : Token) :=
  one publicKind u.standard t ∨ ∃ s, u.additional s ∧ s.1 = t.1
def ordinary (u : Usage) : Practice := ⟨u,fun _ => False⟩
def mixed : Practice := ⟨home,fun s => s = (false,false)⟩
theorem reduction (u : Usage) : applies (ordinary u) = one publicKind u := by
  funext t
  simp [applies,ordinary]
theorem previous (u v : Usage) :
    applies (ordinary u) = applies (ordinary v) ↔
    (lex publicKind u v).wide true = (lex publicKind u v).wide false := by
  rw [reduction,reduction,single,coextension]
theorem overlap :
    applies mixed sampleB ∧ applies (ordinary twin) sampleB ∧
    applies mixed sampleA ∧ ¬ applies (ordinary twin) sampleA ∧
    applies mixed ≠ applies (ordinary twin) := by
  have y : applies mixed sampleA := .inl rfl
  have n : ¬applies (ordinary twin) sampleA := by
    rw [reduction]
    intro h; cases h
  exact ⟨.inr ⟨_,rfl,rfl⟩,.inl rfl,y,n,fun e => n (e ▸ y)⟩
theorem no_merger (K : Type) (classify : Token → K)
    (a b : Token) :
    ¬ (applies mixed = (fun s => classify s = classify a) ∧
      applies (ordinary twin) = (fun s => classify s = classify b)) := by
  rintro ⟨u,v⟩
  obtain ⟨x,y,_,_,e⟩ := overlap
  rw [u] at x
  rw [v] at y
  apply e
  rw [u,v,x.symm.trans y]

theorem incidental (known : Token → Prop) (same : ∀ t, known t → t.1 = publicKind home) :
    applies ⟨home,known⟩ = applies (ordinary home) := by
  rw [reduction]
  funext t
  apply propext
  exact ⟨fun h => h.elim id (fun ⟨s,k,e⟩ => e.symm.trans (same s k)), Or.inl⟩
theorem change (u : Practice) :
    applies u = applies (ordinary u.standard) ↔
      ∀ s, u.additional s → s.1 = publicKind u.standard := by
  rw [reduction]
  constructor
  · intro h s v
    have w : applies u s := .inr ⟨s,v,rfl⟩
    rw [h] at w
    exact w
  intro h
  funext t
  apply propext
  exact ⟨fun g => g.elim id (fun ⟨s,k,e⟩ => e.symm.trans (h s k)),Or.inl⟩

abbrev Large := Option Bool × Bool
def extend (u : Practice) (adopt : Bool) (z : Large) :=
  match z.1 with
  | none => adopt = true
  | some k => applies u (k,z.2)
def reversed : Practice :=
  ⟨trade false ⟨false,true⟩,fun s => s = (true,false)⟩
theorem visitor :
    (∀ t : Token, extend mixed false (some t.1,t.2) ↔ applies mixed t) ∧
    (∀ i, ¬extend mixed false (none,i) ∧ extend mixed true (none,i)) ∧
    publicReport mixed.standard ≠ publicReport reversed.standard ∧
    extend mixed false = extend reversed false := by
  refine ⟨fun _ => Iff.rfl,fun _ => ⟨fun h => Bool.noConfusion h,rfl⟩,?_,?_⟩
  · intro h; cases h
  funext z
  rcases z with ⟨_|(k : Bool),i⟩
  · rfl
  cases k <;> simp [extend,applies,mixed,reversed,one,publicKind,authority,home,trade]

end Revision

end Philosophy.Arguments.TwinEarth
end
