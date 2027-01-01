module

public import Philosophy.Arguments.Gettier.Readings
public import Philosophy.Arguments.Gettier.Comparison

/-!
# Gettier — Justified true belief

Count an independent surviving proof when it sustains belief without the report and figures in
maintaining belief now.
-/

@[expose] public section
namespace Philosophy.Arguments.Gettier

namespace Revision

open Comparison
open Comparison.Policy
abbrev Basis := Ground Facts

def menu (good : Basis) (g : Basis) := g = consulted ∨ g = good

theorem two (p : Policy) (g : Basis) :
    routeKnowledge p (menu g) ↔ passes p g := by
  constructor
  · rintro ⟨x,a | b,t⟩
    · exact False.elim (smith.2.2 p (a ▸ t))
    · exact b ▸ t
  · exact fun h => ⟨g,Or.inr rfl,h⟩

def clean := ground false true false true

theorem offered_only :
    routeKnowledge consequences (menu clean) ∧
    routeKnowledge reliance (menu clean) ∧
    ¬routeKnowledge consequences (menu eye) ∧
    routeKnowledge reliance (menu eye) := by
  have cleanOK := battery.2.1
  have test := battery.2.2.2.2
  exact ⟨(two _ _).mpr (cleanOK.2.2.1.mpr rfl), (two _ _).mpr (cleanOK.2.2.2.mpr rfl),
    fun h => Bool.false_ne_true (test.2.2.1.mp ((two _ _).mp h)),
    (two _ _).mpr (test.2.2.2.mpr rfl)⟩

def usingOnly (p : Policy) (available used : Basis → Prop) :=
  routeKnowledge p (fun g => available g ∧ used g)

theorem conservative (p : Policy) (available used : Basis → Prop)
    (full : ∀ g, available g → used g) :
    usingOnly p available used ↔ routeKnowledge p available := by
  constructor
  · rintro ⟨g,⟨a,_⟩,t⟩
    exact ⟨g,a,t⟩
  · rintro ⟨g,a,t⟩
    exact ⟨g,⟨a,full _ a⟩,t⟩

-- The report arrives first. Inputs to maintenance indicate whether
-- the report and the deduction respectively remain in use.
abbrev Continue := Bool → Bool → Bool
def acts (f : Continue) (good : Basis) (g : Basis) :=
  (g = consulted ∧ f true false = true) ∨
  (g = good ∧ f false true = true ∧ f false false = false)

def dual : Continue := fun r p => r || p
def idle : Continue := fun r _ => r

theorem criterion (p : Policy) (g : Basis) (f : Continue) :
    usingOnly p (menu g) (acts f g) ↔
    passes p g ∧ f false true = true ∧ f false false = false := by
  constructor
  · rintro ⟨x,⟨_,h⟩,t⟩
    rcases h with ⟨rfl,_⟩|⟨rfl,e⟩
    · exact False.elim (smith.2.2 p t)
    · exact ⟨t,e⟩
  · rintro ⟨t,e⟩
    exact ⟨g,⟨Or.inr rfl,Or.inr ⟨rfl,e⟩⟩,t⟩

theorem hearing :
    dual true true = true ∧ idle true true = true ∧
    dual true false = true ∧ idle true false = true ∧
    usingOnly reliance (menu clean) (acts dual clean) ∧
    ¬ usingOnly reliance (menu clean) (acts idle clean) ∧
    usingOnly reliance (menu eye) (acts dual eye) ∧
    ¬ usingOnly reliance (menu eye) (acts idle eye) := by
  have h := offered_only
  simp only [criterion]
  exact ⟨rfl,rfl,rfl,rfl,⟨(two _ _).mp h.2.1,rfl,rfl⟩,fun q => Bool.false_ne_true q.2.1,
    ⟨(two _ _).mp h.2.2.2,rfl,rfl⟩,fun q => Bool.false_ne_true q.2.1⟩

theorem return_to_smith (p : Policy) (a : Basis → Prop) :
    ¬ usingOnly p a (fun g => g = consulted) := by
  rintro ⟨g,⟨_,rfl⟩,t⟩
  exact smith.2.2 p t

-- A fallback can be recruited upon removal of another source.
def backup : Continue := fun r p => if r then true else p
def through (joint : Bool) (f : Continue) (g x : Basis) :=
  acts f g x ∧ (x = consulted ∨ joint = true)

theorem current (p : Policy) (g : Basis) (f : Continue) (joint : Bool) :
    usingOnly p (menu g) (through joint f g) ↔
    usingOnly p (menu g) (acts f g) ∧ joint = true := by
  constructor
  · rintro ⟨x,⟨m,h,d⟩,t⟩
    exact ⟨⟨x,⟨m,h⟩,t⟩,d.resolve_left (fun e => smith.2.2 p (e ▸ t))⟩
  · rintro ⟨⟨x,⟨m,h⟩,t⟩,d⟩
    exact ⟨x,⟨m,h,Or.inr d⟩,t⟩

theorem standby :
    dual = backup ∧ usingOnly reliance (menu clean) (acts backup clean) ∧
    usingOnly reliance (menu clean) (through true dual clean) ∧
    ¬ usingOnly reliance (menu clean) (through false idle clean) ∧
    ¬ usingOnly reliance (menu clean) (through false backup clean) := by
  have eq : dual = backup := by funext r p; cases r <;> rfl
  rw [← eq,current,current,current]
  exact ⟨rfl,hearing.2.2.2.2.1,⟨hearing.2.2.2.2.1,rfl⟩,
    fun h => Bool.false_ne_true h.2,fun h => Bool.false_ne_true h.2⟩

end Revision

end Philosophy.Arguments.Gettier
end
