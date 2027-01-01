module

public import Philosophy.Arguments.Gettier.Reconstruction

/-!
# Gettier — Justified true belief

Does the given route sustain a claim to knowledge?
-/

@[expose] public section
namespace Philosophy.Arguments.Gettier

namespace Comparison

open Reconstruction

variable {W : Type}

structure Ground (W : Type) where
  actual : W
  threat : Claim W
  deny : Claim W → Prop
  depends : Claim W → Prop

inductive Policy where
  | truth | denial | consequences | reliance
open Policy

def qualifies (r : Policy) (g : Ground W) (q : Claim W) : Prop :=
  match r with
  | truth => True
  | denial => g.deny q
  | consequences => ∀ c, Entails q c → Entails c g.threat → g.deny c
  | reliance => ∀ c, Entails q c → Entails c g.threat → g.deny c ∧ g.depends c

def defeated (r : Policy) (g : Ground W) :=
  ∃ q, q g.actual ∧ Entails q g.threat ∧ qualifies r g q

def passes (r : Policy) (g : Ground W) := ¬ defeated r g

def Closed (d : Claim W → Prop) := ∀ q c, Entails q c → d c → d q

theorem filter (g : Ground W) (h : Closed g.deny) (k : Closed g.depends) :
    (defeated consequences g ↔ g.threat g.actual ∧ g.deny g.threat) ∧
    (defeated reliance g ↔ g.threat g.actual ∧ g.deny g.threat ∧ g.depends g.threat) := by
  have refl : Entails g.threat g.threat := fun _ a => a
  constructor
  · constructor
    · rintro ⟨q,a,e,d⟩
      exact ⟨e _ a, d _ e refl⟩
    · rintro ⟨a,d⟩
      exact ⟨_,a,refl,fun c _ e => h _ _ e d⟩
  · constructor
    · rintro ⟨q,a,e,d⟩
      exact ⟨e _ a, d _ e refl⟩
    · rintro ⟨a,d,b⟩
      exact ⟨_,a,refl,fun c _ e => ⟨h _ _ e d,k _ _ e b⟩⟩

theorem first_rules (g : Ground W) (h : Closed g.deny) :
    (defeated truth g ↔ g.threat g.actual) ∧
    (defeated denial g ↔ g.threat g.actual ∧ ∃ q : Claim W, q g.actual ∧ g.deny q) := by
  constructor
  · exact ⟨fun ⟨_,a,e,_⟩ => e _ a, fun a => ⟨_,a,fun _ b => b,trivial⟩⟩
  · constructor
    · rintro ⟨q,a,e,d⟩
      exact ⟨e _ a,q,a,d⟩
    · rintro ⟨b,q,a,d⟩
      exact ⟨fun w => g.threat w ∧ q w,⟨b,a⟩,fun _ x => x.1,h _ q (fun _ x => x.2) d⟩

abbrev Facts := Bool × Bool
def ban (d b : Bool) (q : Claim Facts) :=
  ∀ w, q w → (d = true ∧ w.1 = true) ∨ (b = true ∧ w.2 = true)
def ground (bad against birthplace used : Bool) : Ground Facts :=
  ⟨(bad,true),fun w => w.1 = true,ban against birthplace,ban used false⟩

theorem closed (d b : Bool) : Closed (ban d b) :=
  fun _ _ h e w hw => e w (h w hw)

theorem profile (a d b u : Bool) :
    let g := ground a d b u
    (passes truth g ↔ ¬a = true) ∧
    (passes denial g ↔ ¬(a = true ∧ (d = true ∨ b = true))) ∧
    (passes consequences g ↔ ¬(a = true ∧ d = true)) ∧
    (passes reliance g ↔ ¬(a = true ∧ d = true ∧ u = true)) := by
  let g := ground a d b u
  obtain ⟨t,n⟩ := first_rules g (closed d b)
  obtain ⟨c,r⟩ := filter g (closed d b) (closed u false)
  have test (x y : Bool) : ban x y g.threat ↔ x = true := by
    constructor
    · intro h
      have z := h (true,false) rfl
      simpa using z
    · exact fun h _ w => Or.inl ⟨h,w⟩
  refine ⟨not_congr t,not_congr (n.trans ?_),not_congr (c.trans ?_),not_congr (r.trans ?_)⟩
  · constructor
    · rintro ⟨ha,q,hq,e⟩
      exact ⟨ha,(e _ hq).imp And.left And.left⟩
    · rintro ⟨ha,hd|hb⟩
      · exact ⟨ha,g.threat,ha,(test _ _).mpr hd⟩
      · exact ⟨ha,fun w => w.2 = true,rfl,fun _ h => Or.inr ⟨hb,h⟩⟩
  · exact and_congr_right fun _ => test d b
  · exact and_congr_right fun _ => and_congr (test d b) (test u false)

def agrees (g : Ground Facts) (a b c d : Bool) :=
  (passes truth g ↔ a = true) ∧ (passes denial g ↔ b = true) ∧
  (passes consequences g ↔ c = true) ∧ (passes reliance g ↔ d = true)

theorem battery :
    agrees (ground true true false true) false false false false ∧
    agrees (ground false true false true) true true true true ∧
    agrees (ground true false false false) false true true true ∧
    agrees (ground true false true false) false false true true ∧
    agrees (ground true true false false) false false false true := by
  have h := profile
  unfold agrees
  simp only [(h _ _ _ _).1,(h _ _ _ _).2.1,(h _ _ _ _).2.2.1,(h _ _ _ _).2.2.2]
  simp

def routeKnowledge (r : Policy) (complete : Ground Facts → Prop) :=
  ∃ g, complete g ∧ passes r g

def eye := ground true true false false
def consulted := ground true true false true
def offered (visible : Bool) (g : Ground Facts) :=
  g = consulted ∨ (visible = true ∧ g = eye)

theorem independent (v : Bool) :
    (routeKnowledge reliance (offered v) ↔ v = true) ∧
    ¬routeKnowledge consequences (offered v) := by
  have strong := battery.1
  have weak := battery.2.2.2.2
  constructor
  · constructor
    · rintro ⟨g,rfl|⟨h,_⟩,p⟩
      · exact False.elim (Bool.false_ne_true (strong.2.2.2.mp p))
      · exact h
    · exact fun h => ⟨eye,Or.inr ⟨h,rfl⟩,weak.2.2.2.mpr rfl⟩
  · rintro ⟨g,rfl|⟨_,rfl⟩,p⟩
    · exact Bool.false_ne_true (strong.2.2.1.mp p)
    · exact Bool.false_ne_true (weak.2.2.1.mp p)

theorem smith :
    Job.reasoning.JTB Job.evidence Job.actual ∧
    (Ford.reasoning .barcelona).JTB Ford.evidence Ford.actual ∧
    ∀ r, ¬passes r consulted := by
  refine ⟨Job.case_i.jtb,Ford.case_ii.jtb,?_⟩
  intro r h
  have e := battery.1
  cases r
  · exact Bool.false_ne_true (e.1.mp h)
  · exact Bool.false_ne_true (e.2.1.mp h)
  · exact Bool.false_ne_true (e.2.2.1.mp h)
  · exact Bool.false_ne_true (e.2.2.2.mp h)

end Comparison

end Philosophy.Arguments.Gettier
end
