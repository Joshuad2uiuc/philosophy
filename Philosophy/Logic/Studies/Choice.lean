module

public import Std

@[expose] public section
namespace Philosophy.Logic.Studies.Choice

/-!
# Choosing acceptable worlds and comparing sets of outcomes

Propositions are sets of worlds. Fix a standpoint throughout each evaluation.
For standard deontic logic, `acceptable` is the row of alternatives accessible
from that standpoint. Seriality makes every such row inhabited.

* Paul McNamara and Frederik Van De Putte, *Deontic Logic*, SEP
  [§2.3](https://plato.stanford.edu/entries/logic-deontic/#SDLSema),
  [§§4.1–4.2](https://plato.stanford.edu/entries/logic-deontic/#ChisPuzzSDL)
  and [§6.3](https://plato.stanford.edu/entries/logic-deontic/#RejeCorePrinSDLOBNECOBRM).
* Fenrong Liu and Leon van der Torre, *Preference Logic*, SEP
  [§3.3](https://plato.stanford.edu/entries/logic-preference/#PreLif).
-/

variable {W : Type}

namespace Duty

def ought (acceptable p : W → Prop) := ∀ w, acceptable w → p w

def permitted (acceptable p : W → Prop) := ∃ w, acceptable w ∧ p w

/-- Inheritance used by Ross. -/
theorem weaken {a p q : W → Prop} (hp : ought a p) (h : ∀ w, p w → q w) :
    ought a q := fun w hw => h w (hp w hw)

/-- Three possibilities are leaving the letter, mailing it and burning it.
Only the second is acceptable. The disjunction is not a tautology. -/
theorem ross :
    let mailed := fun w : Fin 3 => w = 1
    let burned := fun w : Fin 3 => w = 2
    (∃ w, mailed w) ∧ ought mailed mailed ∧
      ought mailed (fun w => mailed w ∨ burned w) ∧ ¬ permitted mailed burned ∧
      ¬ (mailed 0 ∨ burned 0) := by
  intro mailed burned
  have h : ought mailed mailed := fun _ hm => hm
  refine ⟨⟨1,rfl⟩,h,weaken h (fun _ hm => Or.inl hm),?_,?_⟩
  · rintro ⟨w,hm,hb⟩
    exact (by decide : (1 : Fin 3) ≠ 2) (Eq.trans (Eq.symm hm) hb)
  · exact (by decide : ¬ ((0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2))

/-- Chisholm's first path mixes an obligation on an implication with an
implication about obligation. Its last premise describes the actual world. -/
def mixed (a go tell : W → Prop) (actual : W) :=
  ought a go ∧ ought a (fun w => go w → tell w) ∧
    (¬ go actual → ought a (fun w => ¬ tell w)) ∧ ¬ go actual

theorem contrary_duties {a go tell : W → Prop} {actual : W}
    (h : mixed a go tell actual) :
    ought a tell ∧ ought a (fun w => ¬ tell w) :=
  ⟨fun w hw => h.2.1 w hw (h.1 w hw), h.2.2.1 h.2.2.2⟩

/-- At a violation, emptiness is exactly the escape from contradiction.
The reverse direction constructs the premises on the same empty row. -/
theorem mixed_iff_empty (a go tell : W → Prop) (actual : W) :
    mixed a go tell actual ↔ ¬ go actual ∧ ¬ ∃ w, a w := by
  constructor
  · intro h
    obtain ⟨must,mustNot⟩ := contrary_duties h
    exact ⟨h.2.2.2, fun ⟨w,hw⟩ => mustNot w hw (must w hw)⟩
  · rintro ⟨absent,empty⟩
    have vacuous (p : W → Prop) : ought a p := fun w hw => (empty ⟨w,hw⟩).elim
    exact ⟨vacuous _, vacuous _, fun _ => vacuous _, absent⟩

/-- Lower numbers mark better outcomes. A condition changes the comparison set. -/
def best (rank : W → Nat) (condition : W → Prop) (w : W) :=
  condition w ∧ ∀ v, condition v → rank w ≤ rank v

def given (rank : W → Nat) (condition p : W → Prop) :=
  ought (best rank condition) p

def overall (rank : W → Nat) (p : W → Prop) :=
  given rank (fun _ => True) p

theorem deontic_detachment {rank : W → Nat} {p q : W → Prop}
    (primary : overall rank p) (conditional : given rank p q) : overall rank q :=
  fun w hw => conditional w ⟨primary w hw, fun v _ => hw.2 v trivial⟩

/- Four outcomes adapted from Xavier Parent, *Preference Semantics for
Hansson-type Dyadic Deontic Logic*, Example 1.1. The rank order here is
go and tell, go silently, stay silent at home, announce but stay home. -/
def goes (w : Fin 4) := w.val < 2
def tells (w : Fin 4) := w.val = 0 ∨ w.val = 3
def stays (w : Fin 4) := ¬ goes w
def silent (w : Fin 4) := ¬ tells w

/-- Stay home at world 2. Factual detachment would give an incorrect
unconditional duty. Each restricted comparison has a best world. -/
theorem neighbors :
    overall Fin.val goes ∧ given Fin.val goes tells ∧ given Fin.val stays silent ∧
    stays 2 ∧ best Fin.val goes 0 ∧ best Fin.val stays 2 ∧
    overall Fin.val tells ∧ ¬ overall Fin.val silent := by
  unfold overall given ought best stays goes silent tells
  decide

end Duty

namespace Preference

/-- `better u v` reads from the preferred outcome to its rival. The first
two definitions follow the opening strict formulas of SEP §3.3. -/
def all_pairs (better : W → W → Prop) (p q : W → Prop) :=
  ∀ v, q v → ∀ u, p u → better u v

def covers (better : W → W → Prop) (p q : W → Prop) :=
  ∀ v, q v → ∃ u, p u ∧ better u v

def dominates (better : W → W → Prop) (u : W) (q : W → Prop) :=
  ∀ v, q v → ¬ better v u

/-- Halpern, *Defining Relative Likelihood in Partially-Ordered Preferential
Structures* (1997), Definition 2.3, using the strict part of his preorder. -/
def guarded (better : W → W → Prop) (p q : W → Prop) :=
  (∃ u, p u) ∧ ∀ v, q v → ∃ u, p u ∧ better u v ∧ dominates better u q

variable {better : W → W → Prop} {p q r : W → Prop}

theorem covers_of_all (live : ∃ u, p u) (h : all_pairs better p q) :
    covers better p q := by
  obtain ⟨u,hu⟩ := live
  exact fun v hv => ⟨u,hu,h v hv u hu⟩

theorem covers_trans (step : ∀ x y z, better x y → better y z → better x z)
    (pq : covers better p q) (qr : covers better q r) : covers better p r := by
  intro v hv
  obtain ⟨y,hy,hyv⟩ := qr v hv
  obtain ⟨x,hx,hxy⟩ := pq y hy
  exact ⟨x,hx,step x y v hxy hyv⟩

/-- One plan can yield 1 or 5 points, another always yields 3. -/
theorem variable_score :
    let more := fun u v : Nat => v < u
    let variablePlan := fun u => u = 1 ∨ u = 5
    let steady := fun u => u = 3
    covers more variablePlan steady ∧ ¬ all_pairs more variablePlan steady ∧
    ¬ covers more steady variablePlan := by
  intro more variablePlan steady
  constructor
  · intro v hv
    change v = 3 at hv
    exact ⟨5,Or.inr rfl,hv.symm ▸ (show 3 < 5 by decide)⟩
  constructor
  · exact fun h => (by decide : ¬ 3 < 1) (h 3 rfl 1 (Or.inl rfl))
  · intro h
    obtain ⟨u,hu,gt⟩ := h 5 (Or.inr rfl)
    change u = 3 at hu
    exact (by decide : ¬ 5 < 3) (hu ▸ (show 5 < u from gt))

/-- Within a track a premium ticket improves on a standard ticket.
Tickets from different tracks are incomparable. -/
def improves (u v : Bool × Bool) := u.1 = v.1 ∧ u.2 = true ∧ v.2 = false

theorem track_order :
    (∀ u, ¬ improves u u) ∧ ∀ x y z, improves x y → improves y z → improves x z := by
  constructor
  · intro u h
    exact (by decide : true ≠ false) (h.2.1.symm.trans h.2.2)
  · intro x y z xy yz
    exact ⟨xy.1.trans yz.1, xy.2.1, yz.2.2⟩

def premium (u : Bool × Bool) := u.2 = true
def standard (u : Bool × Bool) := u.2 = false

theorem two_tracks :
    guarded improves premium standard ∧
    ¬ ∃ u, premium u ∧ ∀ v, standard v → improves u v := by
  constructor
  · refine ⟨⟨(true,true),rfl⟩,fun v h => ⟨(v.1,true),rfl,⟨rfl,rfl,h⟩,?_⟩⟩
    exact fun _ _ betterTicket => (by decide : true ≠ false) betterTicket.2.2
  · rintro ⟨u,_,wins⟩
    exact (by decide : true ≠ false) ((wins (true,false) rfl).1.symm.trans (wins (false,false) rfl).1)

/-- A guarding witness for a set compared to itself could itself be beaten
by another element of that set, contradicting its guard. -/
theorem guarded_irreflexive (better : W → W → Prop) (p : W → Prop) :
    ¬ guarded better p p := by
  rintro ⟨⟨v,hv⟩,all⟩
  obtain ⟨u,hu,_,safe⟩ := all v hv
  obtain ⟨x,hx,beats,_⟩ := all u hu
  exact safe x hx beats

/-- Halpern's Example 2.2 represented by the natural numbers. -/
theorem endless_improvement :
    let more := fun u v : Nat => v < u
    let scores := fun _ : Nat => True
    covers more scores scores ∧ ¬ guarded more scores scores :=
  ⟨fun n _ => ⟨n+1,trivial,Nat.lt_succ_self n⟩, guarded_irreflexive _ _⟩

end Preference

end Philosophy.Logic.Studies.Choice
