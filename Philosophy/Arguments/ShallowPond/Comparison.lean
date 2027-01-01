module

public import Philosophy.Arguments.ShallowPond.Reconstruction

/-!
# Singer — The shallow pond

Does the agent have to forgo the personal advantage to prevent this loss to others?
-/

@[expose] public section
namespace Philosophy.Arguments.ShallowPond

namespace Comparison

open Reconstruction

structure Offer where
  cost : Rat
  gain : Rat

def demands (strict : Bool) (m : Rat) (o : Offer) :=
  o.cost < o.gain ∧
    if strict then o.cost * m ≤ o.gain else o.cost * m < o.gain

def reconciles (strict : Bool) (p r : Offer) :=
  ∃ m : Rat, 1 ≤ m ∧ demands strict m p ∧ ¬ demands strict m r

theorem translated (s : Bool) (m : Rat) (o : Offer)
    (h : 0 < o.cost) (v : o.cost < o.gain) :
    demands s m o ↔ (if s then m ≤ o.gain/o.cost else m < o.gain/o.cost) := by
  cases s
  · exact ⟨fun e => (Rat.lt_div_iff' h).mpr e.2, fun e => ⟨v,(Rat.lt_div_iff' h).mp e⟩⟩
  simp only [demands,v,true_and,ite_true]
  have t := Rat.div_lt_iff' (a := o.gain) (c := m) h
  grind

theorem feasibility (s : Bool) (p r : Offer) (h : 0 < p.cost) (k : 0 < r.cost)
    (hp : p.cost < p.gain) (hr : r.cost < r.gain) :
    reconciles s p r ↔ r.gain/r.cost < p.gain/p.cost := by
  unfold reconciles
  simp only [translated s _ p h hp, translated s _ r k hr]
  have b : (1 : Rat) < r.gain/r.cost := (Rat.lt_div_iff' k).mpr (by simpa)
  constructor
  · rintro ⟨m,u,a,c⟩
    cases s <;> simp at a c <;> grind
  · intro lt
    refine ⟨(r.gain/r.cost + p.gain/p.cost)/2,?_,?_⟩
    · grind
    · cases s <;> simp <;> grind

structure Choice where
  burden : Offer
  killsForGain : Bool := false
  miles : Nat := 0
  inactive : Nat := 0
  prior : Nat := 0

def pondCase : Choice := { burden := ⟨1,10⟩ }
def idle : Choice := {pondCase with inactive := 8}
def nextGift : Choice := {idle with prior := 5, miles := 10000}
def done : Choice := {nextGift with burden := ⟨1,0⟩}
def close : Choice := {nextGift with burden := ⟨3,4⟩}
def tied : Choice := {nextGift with burden := ⟨2,6⟩}
def ship : Choice := { burden := ⟨1090,990*10⟩ }
def allow : Choice := { burden := ⟨4,10⟩ }
def impose : Choice := {allow with killsForGain := true}

def must (s guard : Bool) (m : Rat) (c : Choice) :=
  (guard = true ∧ c.killsForGain = true) ∨ demands s m c.burden

def suite (f : Choice → Prop) (tie harm : Prop) :=
  f pondCase ∧ f idle ∧ f nextGift ∧ ¬ f done ∧ ¬ f close ∧
    (f tied ↔ tie) ∧ f ship ∧ ¬ f allow ∧ (f impose ↔ harm)

theorem strict_rule : suite (must true false 3) True False := by
  unfold suite must demands
  simp only [ite_true]
  decide +kernel

theorem even_rule : suite (must false false 3) False False := by
  unfold suite must demands
  simp only [Bool.false_eq_true,ite_false]
  decide +kernel

theorem limit_rule : suite (must false true 3) False True := by
  unfold suite must demands
  simp only [Bool.false_eq_true,ite_false]
  decide +kernel

theorem symmetry (m : Rat) (s : Bool) : must s false m allow ↔ must s false m impose := by
  simp [must,impose]

def project : Choice := {burden := ⟨2,14⟩}

def stop (s g : Bool) (m : Rat) (offers : List Choice) :=
  ∀ c ∈ offers, ¬ must s g m c

theorem menu :
    stop false true 3 [close] ∧ ¬stop false true 3 [close,project] := by
  constructor
  · simp only [stop,List.mem_singleton,forall_eq,must,demands,Bool.false_eq_true,ite_false]
    decide +kernel
  · intro h
    apply h project (by simp)
    unfold must demands
    simp only [Bool.false_eq_true,ite_false]
    decide +kernel

theorem still (s g : Bool) (p r : Offer)
    (h : 0 < p.cost) (k : 0 < r.cost) (hp : p.cost < p.gain) (hr : r.cost < r.gain) :
    (∃ m : Rat, 1 ≤ m ∧ must s g m ⟨p,false,0,0,0⟩ ∧
       ¬must s g m ⟨r,false,10000,4,5⟩) ↔ r.gain/r.cost < p.gain/p.cost := by
  simpa [must,reconciles] using feasibility s p r h k hp hr

theorem permission (s g : Bool) (m : Rat) (c : Choice) :
    (∃ act : Bool, must s g m c → act = true) ∧
    ((must s g m c → false = true) ↔ ¬must s g m c) :=
  ⟨⟨true,fun _ => rfl⟩,by simp⟩

theorem singer :
    Requires (single 10 (must false true 3 nextGift)) 1 ∧
    ¬Requires (single 0 (must false true 3 done)) 1 ∧
    Requires (appeal 2 9) 6 ∧ ¬Requires (appeal 2 10) 6 := by
  rw [one_rescue,one_rescue,sixth_unit,sixth_unit]
  exact ⟨⟨by decide, limit_rule.2.2.1⟩,fun h => (by decide : ¬0 < (0:Nat)) h.1,
    by decide, by decide⟩

end Comparison

end Philosophy.Arguments.ShallowPond
end
