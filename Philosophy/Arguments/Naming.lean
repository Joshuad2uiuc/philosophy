module

public import Philosophy.Arguments.Naming.Readings
public import Philosophy.Arguments.Naming.Comparison

/-!
# Kripke — Names and descriptions

At fresh naming sites compare the entire denotation profile including absences.
-/

@[expose] public section
namespace Philosophy.Arguments.Naming

namespace Revision

open Reconstruction Comparison

def present : Term Bool Bool := fun w x => w = x
def designation (reset _persist : Bool) := Modal reset renew

theorem carry : ¬ designation false false ∧ ¬ designation false true :=
  ⟨Comparison.preserve.2,Comparison.preserve.2⟩

theorem fresh : designation true false ∧ designation true true :=
  ⟨Comparison.refresh.2,Comparison.refresh.2⟩

def localRole (exist : Term Bool Bool) (reset persist c : Bool) :=
  actualized (if persist then anyone else exist) (relation id) (if reset then c else true)

def Across (exist : Term Bool Bool) (reset persist : Bool) :=
  ∀ c, Equivalent anyone exist tests c (name exist c) (localRole exist reset persist c)

theorem condition (exist : Term Bool Bool) (born : ∀ c, exist c c) (r p : Bool) :
    Across exist r p ↔ r = true ∧ (p = true → ∀ w x, exist w x) := by
  constructor
  · intro h
    have pair (c w x : Bool) := (modal_criterion _ _ _ (actual_single _ _ _) _ _).mp (h c) w
      (.next .here True.intro) x
    have rr : r = true := by
      have ht := ((pair false false false).mp ⟨born _,rfl⟩).2.1
      cases r <;> first | rfl | cases ht
    refine ⟨rr,?_⟩
    intro hp w x
    subst r p
    exact ((pair x w x).mpr ⟨True.intro,rfl,fun _ hx => hx⟩).1
  · rintro ⟨rfl,hp⟩ c
    apply replacement
    intro w _ x
    cases p <;> simp [localRole,actualized,relation,name,sole,anyone] at *
    · exact fun _ h => h.symm
    · cases w <;> cases x <;> grind

theorem with_presence (r p : Bool) : Across present r p ↔ r = true ∧ p = false := by
  rw [condition present (fun _ => rfl)]
  cases r <;> cases p <;> unfold present <;> decide

theorem returned (r p : Bool) : Across anyone r p ↔ Modal r renew := by
  rw [condition _ (fun _ => True.intro)]
  cases r
  · simp [Comparison.preserve.2]
  · simp [anyone,Comparison.refresh.2]

def guardTerm (t : Term Bool Bool) : Term Bool Bool := fun w x => present w x ∧ t w x

theorem guarded (c : Bool) :
    Equivalent anyone present tests c (name present c)
      (guardTerm (localRole present true true c)) := by
  apply replacement
  intro w _ x
  simp [name,guardTerm,localRole,actualized,anyone,relation,sole]
  grind

theorem bare :
    holds anyone present tests (localRole present true true true) true (.box .defined) ∧
    ¬ holds anyone present tests (name present true) true (.box .defined) := by
  constructor
  · exact fun _ _ => ⟨true,True.intro,rfl,fun _ h => h⟩
  · intro all
    obtain ⟨x,h,e⟩ := all false True.intro
    exact Bool.false_ne_true (Eq.trans h e)

end Revision

end Philosophy.Arguments.Naming
end
