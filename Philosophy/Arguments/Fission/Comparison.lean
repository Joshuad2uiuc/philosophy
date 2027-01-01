module

public import Philosophy.Arguments.Fission.Reconstruction

/-!
# Parfit — Personal identity and fission

Do the later actions retain a direct connection to the predecessor's intention of the kind
claimed to branch?
-/

@[expose] public section
namespace Philosophy.Arguments.Fission

namespace Comparison
open Reconstruction
structure Report where
  mark : Bool
  task : Nat
  action : Nat
  sameAgent : Bool := false
  inherited : Bool := true
  actedOn : Bool := true
  arranged : Bool := false

def response (r : Report) := r.inherited && r.actedOn
def outcome (r : Report) := decide (r.task = r.action)
def influence (rs : List Report) :=
  rs.all fun r => outcome r && (response r || r.arranged)
def own (rs : List Report) :=
  rs.all fun r => r.sameAgent && outcome r && response r
def travel : Report := {mark:=false,task:=2,action:=2,sameAgent:=true}
def keep : Report := {mark:=false,task:=0,action:=0}
def change : Report := {mark:=true,task:=1,action:=1}
def external (r : Report) := {r with inherited:=false,actedOn:=false,arranged:=true}
def tests (rule : List Report → Bool) :=
  [[travel], [{travel with action:=3,actedOn:=false,arranged:=true}],
   [keep,keep], [keep,change],
   [{keep with actedOn:=false},{change with mark:=false,actedOn:=false}],
   [keep,{change with action:=0,actedOn:=false}],
   [external keep,external change],[{keep with sameAgent:=true}]].map rule
theorem arranged : tests influence =
    [true,false,true,true,false,false,true,true] := by decide
theorem personal : tests own =
    [true,false,false,false,false,false,false,true] := by decide

def coherent (rs : List Report) :=
  rs.all fun r => rs.all fun s => decide (r.mark = s.mark → r.task = s.task)
def direct (rs : List Report) :=
  coherent rs && rs.all fun r => outcome r && response r
theorem inherited : tests direct =
    [true,false,true,true,false,false,false,true] := by decide
theorem isolate :
    direct [keep,{change with mark:=false}] = false ∧
    direct [keep,{change with inherited:=false}] = false ∧
    direct [keep,{change with actedOn:=false}] = false ∧
    direct [keep,{change with action:=0}] = false := by decide

variable {B M A : Type}
def plan (mark : B → M) (goal : B → A) := ∃ p : M → A, ∀ b, p (mark b) = goal b
theorem policy (mark : B → M) (goal : B → A) (fallback : A) :
    plan mark goal ↔ ∀ b c, mark b = mark c → goal b = goal c := by
  constructor
  · rintro ⟨p,h⟩ b c e
    rw [← h b, ← h c,e]
  · intro h
    classical
    let p := fun m : M => if w : ∃ b, mark b = m then goal w.choose else fallback
    refine ⟨p,?_⟩
    intro b
    have w : ∃ c, mark c = mark b := ⟨b,rfl⟩
    simp only [p,dite_eq_left w]
    exact h _ _ w.choose_spec

theorem exact_test (rs : List Report) :
    direct rs = true ↔ (∃ p : Bool → Nat, ∀ r ∈ rs, p r.mark = r.task) ∧
      ∀ r ∈ rs, r.task = r.action ∧ r.inherited = true ∧ r.actedOn = true := by
  simp only [direct,Bool.and_eq_true,List.all_eq_true,coherent,outcome,response,decide_eq_true_eq]
  apply and_congr_left
  intro _
  have test := policy (fun r : {x // x ∈ rs} => r.val.mark)
      (fun r => r.val.task) 0
  simpa only [plan,Subtype.forall] using test.symm

def heads (world b : Bool) := if world then b else !b
theorem lottery :
    plan (fun pair : Bool × Bool => heads pair.1 pair.2) (fun pair => heads pair.1 pair.2) ∧
    ¬plan (fun pair : Bool × Bool => heads pair.1 pair.2) Prod.snd ∧
    (∀ world, plan (heads world) (@id Bool)) := by
  refine ⟨⟨id,fun _ => rfl⟩,?_,?_⟩
  · intro h
    exact Bool.noConfusion ((policy _ _ true).mp h (true,true) (false,false) rfl)
  · intro world; refine ⟨heads world,?_⟩; intro b; cases b <;> cases world <;> rfl

def completed (report : B → Report) (policyNow : Bool → Nat) : Concern B :=
  fun s b => s b ∧ policyNow (report b).mark = (report b).task ∧
    (report b).task = (report b).action ∧ response (report b) = true

theorem ongoing (report : B → Report) (p : Bool → Nat) :
    PreservesEach (completed report p) := fun _ _ subset b h => ⟨subset b h.1,h.2⟩

def careers (b : Bool) := if b then change else keep
def taskBy (b : Bool) := if b then 1 else 0
theorem double :
    let action := completed careers taskBy
    action both false ∧ action both true ∧ ¬IdentityReading (SurvivesAs action both) := by
  apply double_success _ _ (ongoing _ _) _ trivial trivial (by decide)
  intro b; cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

noncomputable def rethink (s : Bool → Prop) (b : Bool) : Report := by
  classical
  exact if s true ∧ s false ∧ b then {change with action:=0,actedOn:=false} else careers b
def after : Concern Bool := fun s => completed (rethink s) taskBy s
theorem withheld : OneSuccess after ∧ ¬PreservesEach after ∧
    (∀ b, regard both b) ∧ ¬after both true := by
  have one : OneSuccess after := by
    intro b
    cases b <;> simp [after,completed,rethink,Reconstruction.singleton,careers,keep,change,taskBy,response]
  have no : ¬after both true := by simp [after,completed,rethink,both,change]
  exact ⟨one,fun p => no (p _ both (fun _ _ => trivial) true (one true)),fun _ => trivial,no⟩
end Comparison

end Philosophy.Arguments.Fission
end
