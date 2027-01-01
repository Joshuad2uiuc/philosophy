module

public import Philosophy.Arguments.AlternativePossibilities.Reconstruction

/-!
# Frankfurt — Responsibility without alternatives

Does the case supply a counterexample to the claim that direct blame for this wrongful decision
requires a morally significant alternative?
-/

@[expose] public section
namespace Philosophy.Arguments.AlternativePossibilities

namespace Comparison
open Reconstruction

inductive Verdict where | wrongFirst | wrongSecond | refused | noDecision deriving DecidableEq
open Verdict
structure Route where
  voluntary : Bool := true
  choice : Verdict := wrongFirst
  compelled : Bool := false
  understands : Bool := false
  effort : Nat := 0
  deriving DecidableEq

def innocent (r : Route) :=
  r.compelled || r.choice == refused || r.choice == noDecision
def right (r : Route) := r.voluntary && !r.compelled && r.choice == refused
def understood (r : Route) := r.voluntary && innocent r && r.understands
def best (rs : List Route) (r : Route) :=
  r.voluntary && innocent r && decide (0 < r.effort) &&
  rs.all (fun x => !x.voluntary || (decide (x.effort ≤ r.effort) && !right x))
inductive Standard where | changed | escape | attempt deriving DecidableEq
open Standard
def counts (m : Standard) (rs : List Route) (r : Route) :=
  match m with
  | changed => r.choice != wrongFirst
  | escape => understood r
  | attempt => understood r || best rs r

-- A prior judgment is the baseline. Insist on an unchanged actual course.
def blame (granted : Bool) (t : Trace) := granted && t.intention && !t.intervened
def witness (m : Standard) (rs : List Route) (granted : Bool := true)
    (actualControl : Bool := false) :=
  granted && !actualControl && !(rs.any (counts m rs))

theorem transfer {A N S : Type} (g : Setting A N S) (p : S → Bool) (d : Stage)
    (h : History A N) (quiet : g.fires p h = false) (own : g.inclination h = true)
    (m : Standard) (rs : List Route) (credit : Bool) :
    witness m rs credit = true ↔
      blame credit (g.trace p d h) = true ∧
      ∀ r, r ∈ rs → counts m rs r = false := by
  rw [g.dormant_trace p d quiet]
  cases d <;> simp [blame,witness,Setting.trace,Setting.intention,Setting.fires,off,own]

def twoMoves : Setting Bool Unit Bool :=
  ⟨fun h => h.move,fun h => !h.move,fun _ => ⟨true,true,true⟩⟩

theorem timing :
    twoMoves.Forced id .before ∧ twoMoves.Forced id .after ∧
    twoMoves.fires id ⟨false,()⟩ = false ∧
    (∀ h, twoMoves.intention id .before h = true) ∧
    twoMoves.intention id .after ⟨true,()⟩ = false ∧
    blame true (twoMoves.trace id .before ⟨false,()⟩) = true := by
  have hb (d) : twoMoves.Forced id d := by
    rintro ⟨m,_⟩
    rw [Setting.action_equation]
    cases m <;> rfl
  refine ⟨hb _,hb _,rfl,?_,rfl,rfl⟩
  rintro ⟨m,_⟩
  cases m <;> rfl

def blush : Route := {voluntary := false,compelled := true}
def refusal : Route := {choice := refused, understands := true,effort := 2}
def method : Route := {choice := wrongSecond}
def drink : Route := {choice := noDecision}
def attend : Route := {compelled := true, effort := 1}
def notice : Route := {attend with understands := true}
def panic : Route := {choice := noDecision,effort := 1}

theorem common (m : Standard) :
    witness m [blush] = true ∧ witness m [refusal] = false ∧
    witness m [blush] false = false ∧ witness m [] true true = false := by
  cases m <;> decide

theorem detailed :
    witness changed [method] = false ∧ witness changed [drink] = false ∧
    witness changed [attend] = true ∧ witness changed [notice] = true ∧
    witness changed [panic] = false := by decide

theorem exempt :
    witness escape [method] = true ∧ witness escape [drink] = true ∧
    witness escape [attend] = true ∧ witness escape [notice] = false ∧
    witness escape [panic] = true := by decide

theorem doing_best :
    witness attempt [method] = true ∧ witness attempt [drink] = true ∧
    witness attempt [attend] = false ∧ witness attempt [notice] = false ∧
    witness attempt [panic] = false := by decide

theorem boundary (rs : List Route) (g i : Bool) :
    (witness escape rs g i = true ∧ witness attempt rs g i = false) ↔
      witness escape rs g i = true ∧ ∃ r, r ∈ rs ∧ best rs r = true := by
  have split : rs.any (counts attempt rs) =
      (rs.any (counts escape rs) || rs.any (best rs)) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,counts]
    grind
  unfold witness
  rw [split,← List.any_eq_true]
  cases g <;> cases i <;> cases rs.any (counts escape rs) <;> cases rs.any (best rs) <;> decide

theorem priority :
    best [attend,refusal] attend = false ∧
    best [attend,{method with effort := 2}] attend = false ∧
    best [attend,{method with effort := 2,voluntary := false}] attend = true ∧
    witness attempt [attend,{method with effort := 2}] = true ∧
    witness attempt [attend,{method with effort := 2,voluntary := false}] = false := by decide

theorem coexist (m : Standard) (rs : List Route) :
    ∃ t : Trace, blame true t = true ∧
      (witness m rs = true ↔ ∀ r, r ∈ rs → counts m rs r = false) := by
  have h := transfer twoMoves id .before ⟨false,()⟩ timing.2.2.1 rfl m rs true
  simp only [timing.2.2.2.2.2, true_and] at h
  exact ⟨_,timing.2.2.2.2.2,h⟩

-- Moral attention is distinct from difficulty. Awareness concerns two
-- different counterfactuals, taking a step and omitting it.
structure Prospect where
  route : Route
  moral : Nat
  riskIfOmitted : Bool

def improvement (rs : List Prospect) (current : Nat) (r : Prospect) :=
  r.route.voluntary && innocent r.route && r.riskIfOmitted &&
  decide (current < r.moral) &&
  rs.all (fun x => !x.route.voluntary || (decide (x.moral ≤ r.moral) && !right x.route))
def counter (rs : List Prospect) (current : Nat) (credit : Bool := true) :=
  credit && !(rs.any (fun p => understood p.route || improvement rs current p))

def review (aware risk : Bool) : Prospect :=
  ⟨{attend with understands := aware},1,risk⟩
def arithmetic (cost : Nat) : Prospect := ⟨{attend with effort := cost},0,false⟩

theorem independent (aware risk : Bool) (cost current : Nat) :
    counter [review aware risk,arithmetic cost] current =
      (!(aware || (risk && decide (current < 1)))) ∧
    witness escape [(review aware risk).route,(arithmetic cost).route] = (!aware) := by
  cases aware <;> cases risk <;>
    simp [counter,review,arithmetic,improvement,understood,innocent,attend,witness,counts,right]

theorem labor :
    counter [arithmetic 5] 0 = true ∧
    counter [review false true,arithmetic 5] 0 = false ∧
    counter [review false false,arithmetic 5] 0 = true ∧
    counter [review false true,arithmetic 5] 1 = true ∧
    counter [review true false,arithmetic 5] 1 = false := by decide

theorem sensitivity (risk : Bool) :
    counter [⟨blush,0,false⟩] 0 = true ∧
    counter [⟨refusal,2,true⟩] 0 = false ∧
    counter [⟨method,0,false⟩] 0 = true ∧
    counter [⟨blush,0,false⟩] 0 false = false ∧
    counter [⟨drink,0,false⟩] 0 = true ∧
    counter [⟨attend,1,risk⟩] 0 = (!risk) ∧
    counter [⟨notice,1,risk⟩] 0 = false ∧
    counter [⟨panic,1,risk⟩] 0 = (!risk) := by cases risk <;> decide

-- A concrete early controller on an attention move. The ordinary
-- circumstance is the only one admitted in this binary experiment.
def path (a r : Bool) (h : History Bool Unit) : Prospect :=
  if h.move then review a r else ⟨{},0,false⟩

theorem coverage (a r : Bool) :
    (∀ x, x ∈ [review a r] ↔
      ∃ h : History Bool Unit, h.move = true ∧ path a r h = x) ∧
    (∀ h, (path a r h).route.compelled = twoMoves.fires id h ∧
      (path a r h).route.choice = wrongFirst ∧ twoMoves.intention id .before h = true) := by
  constructor
  · intro x
    constructor
    · intro e
      simp at e
      exact ⟨⟨true,()⟩,rfl,e.symm⟩
    · rintro ⟨h,m,e⟩
      simp [path,m] at e
      simp [e]
  · rintro ⟨b,_⟩
    cases b <;> exact ⟨rfl,rfl,rfl⟩

end Comparison

end Philosophy.Arguments.AlternativePossibilities
end
