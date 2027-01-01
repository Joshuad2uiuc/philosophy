module

public import Philosophy.Arguments.Assertion.Reconstruction

/-!
# Heidegger — Assertion and practical interpretation

Has the transition lost the practical distinction needed to decide whether to keep using the
tool?
-/

@[expose] public section
namespace Philosophy.Arguments.Assertion

namespace Comparison
open Reconstruction

inductive Message where | decision | exertion | measurement deriving DecidableEq
open Message
structure Channel where
  content : Message
  spoken : Bool
  order : Bool := false
structure Pair where
  left : Job
  right : Job

def defaultPair : Pair := ⟨trim,framing⟩
def knownLimit : Pair := ⟨⟨2,2⟩,trim⟩
def exchange : Channel := ⟨decision,false,false⟩
def instruction : Channel := ⟨decision,true,false⟩
def property : Channel := ⟨measurement,true,false⟩
def warning : Channel := ⟨exertion,true,false⟩
def scale : Channel := ⟨measurement,false,false⟩
def coded : Channel := ⟨decision,true,false⟩
def relay : Channel := ⟨measurement,true,true⟩
def cut : Channel := {relay with order := false}

def state (c : Channel) (j : Job) : Nat := match c.content with
  | decision => (rich j).toNat
  | measurement => j.weight
  | exertion => (decide (2 < j.weight)).toNat
def info (c : Channel) (j : Job) :=
  (state c j, if c.order then some j.limit else none)
def live (s : Pair) (j : Job) := j = s.left ∨ j = s.right
def works (c : Channel) (s : Pair) :=
  ∃ use : (Nat × Option Nat) → Bool, ∀ j, live s j → correct j (use (info c j))
def loss (c : Channel) (s : Pair) :=
  info c s.left == info c s.right && rich s.left != rich s.right

theorem usable (c : Channel) (s : Pair) : loss c s = false ↔ works c s := by
  constructor
  · intro h
    refine ⟨fun i => if i = info c s.left then rich s.left else rich s.right,?_⟩
    rintro j (rfl|rfl)
    · rw [rich_exact]; simp
    · rw [rich_exact]
      dsimp only
      split
      · rename_i eq
        have a : rich s.left = rich s.right := by
          simp [loss,eq] at h
          exact h
        exact a.symm
      · rfl
  · rintro ⟨f,h⟩
    have a := (rich_exact _ _).mp (h s.left (.inl rfl))
    have b := (rich_exact _ _).mp (h s.right (.inr rfl))
    simp [loss,a,b]
    grind

theorem measurement_only (s : Pair) :
    loss property s = true ↔ s.left.weight = s.right.weight ∧
      ((s.left.limit < s.left.weight ∧ s.right.weight ≤ s.right.limit) ∨
       (s.right.limit < s.right.weight ∧ s.left.weight ≤ s.left.limit)) := by
  simp [loss,info,state,property,rich]
  omega

theorem reunited (s : Pair) : works relay s := by
  refine ⟨fun i => decide (i.1 ≤ i.2.getD 0),?_⟩
  intro j _
  rw [rich_exact]
  rfl

theorem complete (c : Channel) (h : c.content = decision) (s : Pair) : works c s := by
  refine ⟨fun i => i.1 == 1,?_⟩
  intro j _
  rw [rich_exact]
  simp [info,state,h]
  cases rich j <;> decide

inductive Account where | grammar | detached | recipient deriving DecidableEq
open Account
def predict (a : Account) (c : Channel) (s : Pair) :=
  match a with
  | grammar => c.spoken
  | detached => c.content == measurement
  | recipient => loss c s

theorem grammar_cases :
    predict grammar exchange defaultPair = false ∧
    predict grammar instruction defaultPair = true ∧
    predict grammar property defaultPair = true ∧
    predict grammar warning defaultPair = true ∧
    predict grammar coded defaultPair = true ∧
    predict grammar scale defaultPair = false ∧
    predict grammar property knownLimit = true ∧
    predict grammar relay defaultPair = true ∧
    predict grammar cut defaultPair = true := by decide

theorem reading_cases :
    predict detached exchange defaultPair = false ∧
    predict detached instruction defaultPair = false ∧
    predict detached property defaultPair = true ∧
    predict detached warning defaultPair = false ∧
    predict detached coded defaultPair = false ∧
    predict detached scale defaultPair = true ∧
    predict detached property knownLimit = true ∧
    predict detached relay defaultPair = true ∧
    predict detached cut defaultPair = true := by decide

theorem delivery_cases :
    predict recipient exchange defaultPair = false ∧
    predict recipient instruction defaultPair = false ∧
    predict recipient property defaultPair = true ∧
    predict recipient warning defaultPair = true ∧
    predict recipient coded defaultPair = false ∧
    predict recipient scale defaultPair = true ∧
    predict recipient property knownLimit = false ∧
    predict recipient relay defaultPair = false ∧
    predict recipient cut defaultPair = true := by decide

def guide {X : Type} (f : Job → X) (C : Job → Prop) :=
  ∃ d : X → Bool, ∀ j, C j → correct j (d (f j))

theorem recovery {X : Type} (f : Job → X) (C : Job → Prop) :
    guide f C ↔ ∀ j k, C j → C k → f j = f k → rich j = rich k := by
  classical
  constructor
  · rintro ⟨d,h⟩ j k a b e
    exact ((rich_exact _ _).mp (h j a)).trans ((congrArg d e).trans
      ((rich_exact _ _).mp (h k b)).symm)
  · intro h
    refine ⟨fun x => decide (∃ j, C j ∧ f j = x ∧ rich j = true),?_⟩
    intro j a
    rw [rich_exact,Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun p => ⟨j,a,rfl,p⟩,fun ⟨k,b,e,t⟩ => (h k j b a e).symm.trans t⟩

theorem unrestricted :
    ¬ guide (info property) (fun _ => True) ∧ guide (info relay) (fun _ => True) := by
  constructor
  · rintro ⟨d,h⟩
    exact context.2.2 ⟨fun w => d (w,none),fun j => h j trivial⟩
  · exact ⟨fun i => decide (i.1 ≤ i.2.getD 0),fun _ _ => (rich_exact _ _).mpr rfl⟩

-- A warning can stand for replacement in one crew and for effort
-- with continued use in another. A second signal carries the other answer.
def utter (crew : Bool) (j : Job) := crew ^^ rich j
def attends (tag : Bool → Bool) :=
  ∃ f : Bool → Bool → Bool, ∀ crew j, correct j (f (tag crew) (utter crew j))

theorem workshop (crew : Bool) :
    guide (utter crew) (fun _ => True) := by
  refine ⟨fun v => crew ^^ v,fun j _ => (rich_exact _ _).mpr ?_⟩
  unfold utter
  cases crew <;> cases rich j <;> decide

theorem conflict :
    utter true trim = utter false framing ∧ correct trim false ∧ correct framing true ∧
    ¬ ∃ f : Bool → Bool, ∀ c j, live defaultPair j → correct j (f (utter c j)) := by
  refine ⟨rfl,context.2.1,context.1,?_⟩
  rintro ⟨f,h⟩
  have a : false = f true := (rich_exact _ _).mp (h true trim (.inl rfl))
  have b : true = f true := (rich_exact _ _).mp (h false framing (.inr rfl))
  exact Bool.noConfusion (a.trans b.symm)

theorem tag_criterion (tag : Bool → Bool) :
    attends tag ↔ tag true ≠ tag false := by
  constructor
  · rintro ⟨f,h⟩ same
    have a : false = f (tag true) true := (rich_exact _ _).mp (h true trim)
    have b : true = f (tag false) true := (rich_exact _ _).mp (h false framing)
    rw [same] at a
    exact Bool.noConfusion (a.trans b.symm)
  · intro ne
    refine ⟨fun t b => (t == tag true) ^^ b,fun c j => (rich_exact _ _).mpr ?_⟩
    have h : (tag c == tag true) = c := by cases c <;> simp [Ne.symm ne]
    dsimp only
    rw [h]
    unfold utter
    cases c <;> cases rich j <;> decide

-- One example, with its associated correct action, reveals the convention.
def lesson (c : Bool) (j : Job) := utter c j ^^ rich j
theorem teaching (sample : Bool → Job) :
    attends (fun c => lesson c (sample c)) ∧ ¬ attends (fun _ => true) := by
  rw [tag_criterion,tag_criterion]
  unfold lesson utter
  cases rich (sample true) <;> cases rich (sample false) <;> decide

end Comparison

end Philosophy.Arguments.Assertion
end
