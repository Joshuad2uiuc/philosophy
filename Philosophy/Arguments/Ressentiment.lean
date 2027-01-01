module

public import Philosophy.Arguments.Ressentiment.Readings
public import Philosophy.Arguments.Ressentiment.Comparison

/-!
# Nietzsche — Ressentiment and the slave revolt in morality

Trace condemnation and conviction to the specific evaluation. If the question concerns the
origin of a later conviction, also test for dependence on an earlier evaluation.
-/

@[expose] public section
namespace Philosophy.Arguments.Ressentiment

namespace Revision
open Comparison

structure Judgment where
  debtor : Nat
  occasion : Nat
  report : Person
  canPunish : Bool
  confidence : Bool

def somewhere (r : Rule) (js : List Judgment) :=
  js.any fun a => r a.report
def selected (r : Rule) (js : List Judgment) (i t : Nat) :=
  js.any fun a => a.debtor == i && a.occasion == t && r a.report

def reactive (i t : Nat) : Judgment := ⟨i,t,believer,false,false⟩
def generous (i t : Nat) : Judgment :=
  ⟨i,t,{speaker with grudge := false, condemnsFromIt := false, byOpposition := false},true,true⟩
def weak := [reactive 0 0,generous 1 0]
def strong := [generous 0 0,reactive 1 0]

theorem scope (r : Rule) (js : List Judgment) :
    somewhere r js = true ↔ ∃ i t, selected r js i t = true := by
  simp only [somewhere,selected,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨j,h,k⟩; exact ⟨j.debtor,j.occasion,j,h,⟨rfl,rfl⟩,k⟩
  · rintro ⟨_,_,j,h,_,k⟩; exact ⟨j,h,k⟩

theorem erasure (r : Rule) :
    somewhere r weak = somewhere r strong := by
  simp [somewhere,weak,strong,reactive,generous,Bool.or_comm]

theorem portraits :
    somewhere fromWithin weak = true ∧ somewhere fromWithin strong = true ∧
    somewhere disavow weak = true ∧ somewhere disavow strong = true ∧
    weak.all (fun j => j.report.accepts && j.report.promotes) = true ∧
    strong.all (fun j => j.report.accepts && j.report.promotes) = true := by decide

theorem separated :
    selected fromWithin weak 0 0 = true ∧ selected fromWithin strong 0 0 = false ∧
    selected disavow weak 0 0 = true ∧ selected disavow strong 0 0 = false ∧
    selected fromWithin weak 1 0 = false ∧ selected fromWithin strong 1 0 = true := by decide

theorem grounded (js : List Judgment) (i t : Nat) :
    selected fromWithin js i t = true ↔
      ∃ j ∈ js, j.debtor = i ∧ j.occasion = t ∧
        Reconstruction.praises (record j.report) Reconstruction.Trait.restraint ∧
        j.report.byOpposition = true ∧ j.report.accepts = true := by
  simp [selected,historical,and_assoc]

def restrict (r : Rule) (i t : Nat) : Rule :=
  fun p => selected r [⟨i,t,p,false,false⟩] i t

theorem recovers (r : Rule) (i t : Nat) : restrict r i t = r := by
  funext p
  simp [restrict,selected]

theorem all_old (i t : Nat) :
    tests (restrict fromWithin i t) =
      [true,true,false,true,false,false,false,false,true] ∧
    tests (restrict disavow i t) =
      [false,true,false,false,false,false,false,false,true] := by
  rw [recovers,recovers]
  exact ⟨approval,evasion⟩

theorem value (j : Judgment) (h : selected fromWithin [j] j.debtor j.occasion = true) :
    (∃ need, Reconstruction.helps Reconstruction.receivers need
      (Reconstruction.praises (record j.report) Reconstruction.Trait.restraint)) ∧
    (∃ need, Reconstruction.hurts Reconstruction.receivers need
      (Reconstruction.praises (record j.report) Reconstruction.Trait.restraint)) :=
  value_open _ (by simpa [selected] using h)

-- One debtor over time. Dependence on a retained standard is a further input.
structure Diary where
  entry : Nat → Judgment
  drawsOn : Nat → Nat → Prop

inductive rooted (d : Diary) : Nat → Prop where
| now {n} (h : fromWithin (d.entry n).report = true) : rooted d n
| via {n m} (h : rooted d n) (earlier : n < m) (link : d.drawsOn n m)
    (used : (d.entry m).report.accepts = true) : rooted d m

theorem past (d : Diary) (n : Nat) (h : rooted d n) :
    ∃ i, i ≤ n ∧ fromWithin (d.entry i).report = true := by
  induction h with
  | now p => exact ⟨_,Nat.le_refl _,p⟩
  | via _ e _ _ ih =>
    obtain ⟨i,h,k⟩ := ih
    exact ⟨i,Nat.le_trans h (Nat.le_of_lt e),k⟩

theorem cut (d : Diary) (n : Nat) (h : ∀ t, t < n → ¬ d.drawsOn t n) :
    rooted d n ↔ fromWithin (d.entry n).report = true := by
  refine ⟨?_,rooted.now⟩
  intro p
  cases p with
  | now p => exact p
  | via _ e k _ => exact (h _ e k).elim

def later (relies trusts : Bool) : Diary :=
  ⟨fun n => if n = 0 then reactive 0 0 else {(generous 0 n) with confidence := trusts, report := {(generous 0 n).report with accepts := relies || trusts}},
    fun i j => i = 0 ∧ j = 1 ∧ relies = true⟩
def summaryOf (relies : Bool) :=
  let d := later relies true
  [d.entry 0,d.entry 1]

theorem routes (relies trusts : Bool) :
    (rooted (later relies trusts) 1 ↔ relies = true) ∧
    ((later relies trusts).entry 1).canPunish = true := by
  refine ⟨⟨?_,fun r => .via (.now (n:=0) rfl) (by decide) ⟨rfl,rfl,r⟩ (by simp [later,r])⟩,rfl⟩
  intro p
  cases p with
  | now h => exact Bool.noConfusion (show false = true from h)
  | via _ _ h _ => exact h.2.2

theorem two_occasions :
    summaryOf true = summaryOf false ∧
    selected fromWithin (summaryOf true) 0 0 = true ∧
    selected fromWithin (summaryOf true) 0 1 = false ∧
    selected fromWithin (summaryOf false) 0 1 = false ∧
    rooted (later true true) 1 ∧ ¬ rooted (later false true) 1 :=
  ⟨rfl,rfl,rfl,rfl,(routes true _).1.mpr rfl,
    fun h => Bool.noConfusion ((routes false _).1.mp h)⟩

def approves (d : Diary) (removeIdeal removeConfidence : Bool) :=
  (rooted d 1 ∧ removeIdeal = false) ∨
  ((d.entry 1).confidence = true ∧ removeConfidence = false)

theorem mixed (relies trusts : Bool) :
    (approves (later relies trusts) false false ↔ relies = true ∨ trusts = true) ∧
    (approves (later relies trusts) true false ↔ trusts = true) ∧
    (approves (later relies trusts) false true ↔ relies = true) ∧
    ¬ approves (later relies trusts) true true := by
  simp only [approves,(routes _ _).1]
  simp [later]

theorem agreement (a b : Bool) :
    approves (later a b) false false ↔
      ((later a b).entry 1).report.accepts = true := by
  rw [(mixed a b).1]
  simp [later]

theorem pure :
    rooted (later true false) 1 ∧
    ¬ fromWithin ((later true false).entry 1).report = true ∧
    approves (later true false) false false ∧ ¬ approves (later true false) true false :=
  ⟨(routes true false).1.mpr rfl,by decide,(mixed _ _).1.mpr (.inl rfl),
    fun h => Bool.noConfusion ((mixed _ _).2.1.mp h)⟩

end Revision

end Philosophy.Arguments.Ressentiment
end
