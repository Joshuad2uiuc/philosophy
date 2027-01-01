module

public import Philosophy.Arguments.FreeSpeech.Reconstruction

/-!
# Mill — The case for free speech

When can Mill's protection for a dissident opinion be withdrawn for this particular use?
-/

@[expose] public section
namespace Philosophy.Arguments.FreeSpeech

namespace Comparison
open Reconstruction

-- A dissemination channel is indexed by the occasion of its use.
structure Act where
  print : Bool
  imminent : Bool
  instigates : Bool
structure Record where
  act : Act
  overt : Bool
  probable : Bool
  defensiveAuthority : Bool
def topic : Forum Bool Unit Act Bool := ⟨fun _ => (),fun _ w => w⟩
def safeCopy (a : Act) : Act := {a with print := true, imminent := false, instigates := false}
def threat (a : Act) := a.imminent = true
def function (a : Act) := a.instigates = true
abbrev Basis := Act → Prop
def immunized (p : Basis) (a : Act) := ¬ p a
def simple (p : Basis) (e : Record) := p e.act

def general : Act := ⟨true,false,false⟩
def outside (placard : Bool) : Act := ⟨placard,true,true⟩
def report : Act := ⟨true,true,false⟩

theorem gain (C : Act → Prop) :
    Answerable (view topic C) id ↔ ∃ a, C a := by
  rw [discussion_iff]
  constructor
  · intro k
    obtain ⟨a,t,_⟩ := k false true rfl (by decide)
    exact ⟨a,t⟩
  rintro ⟨a,t⟩ _ _ _ n
  exact ⟨a,t,n⟩

theorem local_rows :
    (∀ p, p = threat ∨ p = function →
      ¬p general ∧ (∀ b, p (outside b)) ∧ Answerable (view topic (immunized p)) id) ∧
    threat report ∧ ¬function report := by
  refine ⟨?_,rfl,by simp [function,report]⟩
  rintro p (rfl|rfl) <;> rw [gain] <;>
    exact ⟨by simp [threat,function,general],fun _ => rfl, general,by
      simp [immunized,threat,function,general]⟩

theorem overreach (p : Basis) (h : p = threat ∨ p = function) :
    simple p ⟨outside false,false,false,true⟩ ∧
    simple p ⟨outside false,true,false,true⟩ ∧
    simple p ⟨outside false,true,true,false⟩ := by
  rcases h with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

def warrant (r : Record) :=
  function r.act ∧ r.overt = true ∧ r.probable = true ∧ r.defensiveAuthority = true
def note (p : Basis) (r : Record) := p r.act ∧ warrant r

theorem direct (r : Record) : simple function r ↔ function r.act := Iff.rfl

theorem review (p : Basis) (h : p = threat ∨ p = function) :
    (∀ r, ¬function r.act → ¬note p r) ∧
    (∀ r, r.overt = false → ¬note p r) ∧
    (∀ r, r.probable = false → ¬note p r) ∧
    (∀ r, r.defensiveAuthority = false → ¬note p r) ∧
    (∀ r, threat r.act → function r.act → r.overt = true →
      r.probable = true → r.defensiveAuthority = true → note p r) := by
  refine ⟨fun _ e a => e a.2.1,?_,?_,?_,?_⟩
  · exact fun _ e a => Bool.noConfusion (e.symm.trans a.2.2.1)
  · exact fun _ e a => Bool.noConfusion (e.symm.trans a.2.2.2.1)
  · exact fun _ e a => Bool.noConfusion (e.symm.trans a.2.2.2.2)
  intro r t k o u j
  exact ⟨h.elim (fun e => e.symm ▸ t) (fun e => e.symm ▸ k),k,o,u,j⟩

theorem fault_line (r : Record) :
    (note function r ↔ warrant r) ∧
    (note threat r → note function r) ∧
    (note function r ∧ ¬note threat r ↔ warrant r ∧ ¬threat r.act) := by
  unfold note warrant
  grind

theorem preservation (p : Basis) (h : p = threat ∨ p = function) (a : Act) :
    Answerable (view topic (fun x => x = a)) id ∧
    ¬Answerable (view topic (fun _ => False)) id ∧
    Answerable (view topic (fun x => x = safeCopy a ∧ immunized p x)) id := by
  simp only [gain]
  rcases h with rfl|rfl <;> simp [safeCopy,immunized,threat,function]

theorem no_reading (p : Basis) (h : p = threat ∨ p = function) :
    ¬Answerable (fun w : Act × Bool => topic.contribution w.1 w.2)
      (fun w => p w.1) := by
  rintro ⟨f,t⟩
  have k : p general = p (outside false) :=
    (t (general,true)).symm.trans (t (outside false,true))
  exact (local_rows.1 _ h).1 (k.symm ▸ (local_rows.1 _ h).2.1 false)

def delayed : Record := ⟨⟨true,false,true⟩,true,true,true⟩
def uptake : Record := ⟨report,true,true,true⟩
theorem changes :
    note function delayed ∧ ¬note threat delayed ∧
    (∀ p : Basis, ¬note p uptake) ∧ threat uptake.act ∧
    (∀ w, topic.contribution delayed.act w = topic.contribution uptake.act w) := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,fun h => Bool.noConfusion (show false = true from h.1),
    fun _ h => Bool.noConfusion (show false = true from h.2.1),rfl,fun _ => rfl⟩
end Comparison

end Philosophy.Arguments.FreeSpeech
end
