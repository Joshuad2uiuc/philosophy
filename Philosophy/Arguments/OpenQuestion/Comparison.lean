module

public import Philosophy.Arguments.OpenQuestion.Reconstruction

/-!
# Moore — The open question argument

When may a speaker reject the particular desire analysis of good, and may a critic then reject
a synthetic property identity?
-/

@[expose] public section
namespace Philosophy.Arguments.OpenQuestion

namespace Comparison
open Reconstruction

-- The wish at depth 2 is the subject throughout. Give its proposed
-- fourth-order test two independently checkable conjuncts.
structure Point where
  required : Bool
  rest : Bool
  further : Bool
  judgment : Bool
  deriving DecidableEq

def reports (s : Point) (n : Nat) :=
  if n = 4 then s.required && s.rest else if n = 6 then s.further else n == 2
def proposal := Desire.proposal 2
-- A separate sixth-order condition on the same subject.
def rival := Test.ask 6 (.answer true) (.answer false)
def agreesAt (q : Test) (s : Point) := value reports s q == s.judgment

theorem substitute (s : Point) :
    value reports s proposal = (s.required && s.rest) ∧
    value reports s rival = s.further := by
  simp [proposal,rival,Desire.proposal,value,reports]

theorem omitted (s : Point) (no : s.required = false) (yes : s.judgment = true) :
    agreesAt proposal s = false := by
  simp [agreesAt,(substitute s).1,no,yes]

inductive Status where
  | world | certified | competent | reflected | corrected
  deriving DecidableEq
open Status
inductive Mode where | first | possible | scrutiny | established deriving DecidableEq
inductive Goal where | meaning | property deriving DecidableEq
open Mode Goal
abbrev Evidence := List (Status × Point)
def admit (m : Mode) (g : Goal) (tag : Status) : Bool :=
  tag == world || (g == meaning && match m with
    | first => true
    | possible => false
    | scrutiny => tag == certified || tag == reflected
    | established => tag == certified)

def points (m : Mode) (g : Goal) (e : Evidence) :=
  (e.filter (fun x => admit m g x.1)).map Prod.snd
def reject (m : Mode) (g : Goal) (q : Test) (e : Evidence) :=
  (points m g e).any (fun x => !(agreesAt q x))

theorem criterion (m : Mode) (g : Goal) (q : Test) (e : Evidence) :
    reject m g q e = true ↔
    ¬ Expresses (fun s => s ∈ points m g e) reports Point.judgment q := by
  simp [reject,List.any_eq_true,agreesAt,Expresses]

theorem modal_limit (m : Mode) (q : Test) (e : Evidence) :
    reject m property q e = reject possible meaning q e := by
  have a : (fun x : Status × Point => admit m property x.1) =
      (fun x => admit possible meaning x.1) := by
    funext x
    simp [admit]
  simp only [reject,points,a]

def shared : Evidence := [(world,⟨true,true,true,true⟩),(world,⟨false,true,false,false⟩)]
def doubt (s : Status) : Evidence := (s,⟨true,true,false,false⟩) :: shared
def reverseDoubt (s : Status) : Evidence := (s,⟨false,true,true,true⟩) :: shared

theorem populated (m : Mode) (g : Goal) (extra : Evidence) :
    ∃ x y, x ∈ points m g (extra ++ shared) ∧ y ∈ points m g (extra ++ shared) ∧
      x.judgment = true ∧ y.judgment = false ∧
      value reports x proposal = true ∧ value reports y proposal = false := by
  refine ⟨⟨true,true,true,true⟩,⟨false,true,false,false⟩,?_,?_,rfl,rfl,rfl,rfl⟩ <;>
    simp [points,shared,admit]

theorem controls (m : Mode) :
    reject m meaning proposal shared = false ∧
    reject m meaning proposal (doubt world) = true ∧
    reject m property proposal (doubt reflected) = false ∧
    reject m property proposal (doubt world) = true ∧
    reject m meaning rival (doubt world) = false := by
  cases m <;> decide

theorem first_pass :
    reject first meaning proposal (doubt corrected) = true ∧
    reject first meaning proposal (doubt reflected) = true ∧
    reject first meaning proposal (reverseDoubt reflected) = true := by decide

theorem world_only :
    reject possible meaning proposal (doubt corrected) = false ∧
    reject possible meaning proposal (doubt reflected) = false ∧
    reject possible meaning proposal (reverseDoubt reflected) = false := by decide

structure Review where
  wording : Bool
  facts : Bool
  reasoning : Bool
  flaw : Bool
def assess (r : Review) : Status :=
  if r.flaw then corrected else if r.wording && r.facts && r.reasoning then reflected else competent
def audit (r : Review) (x : Point) (e : Evidence) := (assess r,x)::e

theorem scrutiny_effect (r : Review) (x : Point) (q : Test) (e : Evidence) :
    reject scrutiny meaning q (audit r x e) = true ↔
      (r.flaw = false ∧ r.wording = true ∧ r.facts = true ∧ r.reasoning = true ∧
        value reports x q ≠ x.judgment) ∨ reject scrutiny meaning q e = true := by
  cases r with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [audit,reject,points,admit,assess,agreesAt]

theorem survives :
    reject scrutiny meaning proposal (doubt corrected) = false ∧
    reject scrutiny meaning proposal (doubt reflected) = true ∧
    reject scrutiny meaning proposal (reverseDoubt reflected) = true ∧
    reject scrutiny meaning proposal (doubt competent) = false := by decide

theorem caution :
    reject established meaning proposal (doubt corrected) = false ∧
    reject established meaning proposal (doubt reflected) = false ∧
    reject established meaning proposal (reverseDoubt reflected) = false ∧
    reject established meaning proposal (doubt certified) = true ∧
    reject possible meaning proposal (doubt certified) = false ∧
    reject established property proposal (doubt certified) = false := by decide

theorem receiver (m : Mode) (q : Test) (e : Evidence) :
    reject m property q e = true → reject m meaning q e = true := by
  induction e with
  | nil => exact fun h => h
  | cons x xs ih =>
    rcases x with ⟨s,p⟩
    cases m <;> cases s <;> simp [reject,points,admit] at * <;> grind

-- Test the stronger identity inference criticized under OQA–1.
def identify (_g : Goal) (q : Test) (e : Evidence) := reject scrutiny meaning q e

theorem illicit :
    identify meaning proposal shared = false ∧
    identify meaning proposal (doubt corrected) = false ∧
    identify meaning proposal (doubt reflected) = true ∧
    identify meaning proposal (reverseDoubt reflected) = true ∧
    identify meaning proposal (doubt world) = true ∧
    identify property proposal (doubt reflected) = true ∧
    identify property proposal (doubt world) = true ∧
    identify meaning rival (doubt world) = false ∧
    Expresses (fun s => s ∈ points scrutiny property (doubt reflected))
      reports Point.judgment proposal := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  apply Classical.byContradiction
  intro no
  exact Bool.noConfusion ((criterion scrutiny property proposal (doubt reflected)).mpr no)

-- Target objections individually. The newest entry for each source
-- replaces the earlier provisional objection. Worlds remain independent.
abbrev Log := List (Nat × Review × Point)
def status (history : Log) (id : Nat) : Option (Review × Point) :=
  history.lookup id
def updated (g : Goal) (q : Test) (base : Evidence) (history : Log) : Prop :=
  reject scrutiny g q base = true ∨
  ∃ id r x, status history id = some (r,x) ∧ g = meaning ∧
    assess r = reflected ∧ value reports x q ≠ x.judgment
def checked : Review := ⟨true,true,true,false⟩
def answered : Review := {checked with flaw := true}
def challenge : Point := ⟨true,true,false,false⟩
def recent : Log := [(0,checked,challenge)]

theorem replace_only (g : Goal) (q : Test) (base : Evidence) (history : Log)
    (i : Nat) (r : Review) (x : Point) :
    updated g q base ((i,r,x)::history) ↔
    reject scrutiny g q base = true ∨
    (g = meaning ∧ assess r = reflected ∧ value reports x q ≠ x.judgment) ∨
    ∃ j s y, j ≠ i ∧ status history j = some (s,y) ∧ g = meaning ∧
      assess s = reflected ∧ value reports y q ≠ y.judgment := by
  unfold updated
  constructor
  · rintro (k|⟨j,s,y,e,h,w,o⟩)
    · exact .inl k
    by_cases a : j = i
    · subst j
      simp [status,List.lookup] at e
      obtain ⟨rfl,rfl⟩ := e
      exact .inr (.inl ⟨h,w,o⟩)
    · have b : (j == i) = false := by simp [a]
      exact .inr (.inr ⟨j,s,y,a,by simpa [status,List.lookup,b] using e,h,w,o⟩)
  · rintro (k|⟨g,h,w⟩|⟨j,s,y,a,e,h,w,o⟩)
    · exact .inl k
    · exact .inr ⟨i,r,x,by simp [status,List.lookup],g,h,w⟩
    · have b : (j == i) = false := by simp [a]
      exact .inr ⟨j,s,y,by simpa [status,List.lookup,b] using e,h,w,o⟩

theorem histories :
    updated meaning proposal shared recent ∧
    ¬ updated meaning proposal shared ((0,answered,challenge)::recent) ∧
    updated meaning proposal shared ((1,answered,challenge)::recent) ∧
    updated meaning proposal (doubt world) ((0,answered,challenge)::recent) := by
  refine ⟨.inr ⟨0,checked,challenge,rfl,rfl,rfl,by decide⟩,?_,
    .inr ⟨0,checked,challenge,rfl,rfl,rfl,by decide⟩,.inl rfl⟩
  rw [replace_only]
  simp [recent,status,List.lookup,checked,answered,assess,reject,points,shared,admit,agreesAt,
    proposal,Desire.proposal,value,reports]

theorem unchanged (q : Test) (e : Evidence) (h : Log) :
    (updated property q e h ↔ reject scrutiny property q e = true) ∧
    ∀ g, updated g q e [] ↔ reject scrutiny g q e = true := by
  simp [updated,status,List.lookup]

theorem history_tests :
    ¬ updated meaning proposal shared [] ∧
    ¬ updated meaning proposal shared ((0,answered,challenge)::recent) ∧
    updated meaning proposal shared recent ∧
    updated meaning proposal shared [(1,checked,⟨false,true,true,true⟩)] ∧
    updated meaning proposal (doubt world) [] ∧
    ¬ updated property proposal shared recent ∧
    updated property proposal (doubt world) [] ∧
    ¬ updated meaning rival (doubt world) [] := by
  exact ⟨fun h => Bool.noConfusion ((unchanged _ _ []).2 _ |>.mp h),histories.2.1,
    histories.1,.inr ⟨1,_,_,rfl,rfl,rfl,by decide⟩,.inl rfl,
    fun h => Bool.noConfusion ((unchanged _ _ _).1.mp h),.inl rfl,
    fun h => Bool.noConfusion ((unchanged _ _ []).2 _ |>.mp h)⟩

end Comparison

end Philosophy.Arguments.OpenQuestion
end
