module

public import Init

/-!
# What does a valid argument require of a believer?

A synchronic application of John MacFarlane's Table 1 (2004), following
Florian Steinberger, *The Normative Status of Logic*, SEP §§3.1 and 4.
Classical propositional consequence stays fixed. We interpret strict
obligation by quantifying over all permitted profiles at one assessment.
This interpretation and the alarm cases are reconstructions. A permitted
profile need not describe an action, or a later stage of deliberation.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Norms

inductive Formula (A : Type) where
  | atom (a : A)
  | neg (p : Formula A)
  | imp (p q : Formula A)

inductive Attitude where
  | accept
  | reject
  | suspend

open Formula Attitude
variable {A : Type}

def truth (v : A → Bool) : Formula A → Bool
  | atom a => v a
  | neg p => !(truth v p)
  | imp p q => !(truth v p) || truth v q

def Entails (premises : List (Formula A)) (c : Formula A) : Prop :=
  ∀ v, (∀ p ∈ premises, truth v p = true) → truth v c = true

abbrev Profile (A : Type) := Formula A → Attitude

def Accepts (b : Profile A) (premises : List (Formula A)) : Prop :=
  ∀ p ∈ premises, b p = accept

structure Assessment (A : Type) where
  actual : Profile A
  allowed : Profile A → Prop
  live : ∃ b, allowed b

def Ought (m : Assessment A) (condition : Profile A → Prop) : Prop :=
  ∀ b, m.allowed b → condition b

/-- Co+ puts the current acceptance of the premises outside the obligation. -/
def Narrow (m : Assessment A) (ps : List (Formula A)) (c : Formula A) : Prop :=
  Entails ps c → Accepts m.actual ps → Ought m (fun b => b c = accept)

/-- Wo+ checks the implication within each permitted profile. -/
def Wide (m : Assessment A) (ps : List (Formula A)) (c : Formula A) : Prop :=
  Entails ps c → Ought m (fun b => Accepts b ps → b c = accept)

/-- Wo− prohibits rejecting the conclusion while accepting the premises. -/
def WideNegative (m : Assessment A) (ps : List (Formula A)) (c : Formula A) : Prop :=
  Entails ps c → Ought m (fun b => Accepts b ps → b c ≠ reject)

theorem detachment {m : Assessment A} {ps : List (Formula A)} {c : Formula A}
    (valid : Entails ps c) (bridge : Wide m ps c)
    (required : Ought m (fun b => Accepts b ps)) :
    Ought m (fun b => b c = accept) :=
  fun b permitted => bridge valid b permitted (required b permitted)

theorem modus_ponens (p q : Formula A) : Entails [p,imp p q] q := by
  intro v h
  have a := h p (by simp)
  have rule := h (imp p q) (by simp)
  simpa [truth,a] using rule

namespace Alarm
/-- The sensor fires. If the sensor fires, the alarm sounds. -/
inductive Signal where | sensor | alarm
open Signal
def reasons := [atom sensor, imp (atom sensor) (atom alarm)]

/-- Profiles agree on the rule and suspend on unrelated formulas. -/
def report (input output : Attitude) : Profile Signal
  | atom sensor => input
  | atom alarm => output
  | imp (atom sensor) (atom alarm) => accept
  | _ => suspend

def review : Assessment Signal where
  actual := report accept suspend
  allowed b := b = report accept accept ∨ b = report suspend reject
  live := ⟨_,.inl rfl⟩

/-- One admissible profile accepts both premises and the conclusion.
Another questions the sensor report and rejects the conclusion. -/
theorem withdrawal :
    Entails reasons (atom alarm) ∧ Accepts review.actual reasons ∧
    (∃ b, review.allowed b ∧ Accepts b reasons) ∧
    (∃ b, review.allowed b ∧ b (atom sensor) = suspend ∧ b (atom alarm) = reject) ∧
    Wide review reasons (atom alarm) ∧ ¬Narrow review reasons (atom alarm) ∧
    ¬Ought review (fun b => b (atom alarm) = accept) := by
  have valid := modus_ponens (atom sensor) (atom alarm)
  have accepts (a : Attitude) : Accepts (report accept a) reasons := by
    simp [Accepts,reasons,report]
  have free : ¬Ought review (fun b => b (atom alarm) = accept) :=
    fun h => Attitude.noConfusion (h _ (.inr rfl))
  refine ⟨valid,accepts _,⟨_,.inl rfl,accepts _⟩,⟨_,.inr rfl,rfl,rfl⟩,
    ?_,fun h => free (h valid (accepts _)),free⟩
  rintro _ b (rfl|rfl) h
  · rfl
  exact Attitude.noConfusion (h (atom sensor) (by simp [reasons]))

def pending : Assessment Signal where
  actual := report accept suspend
  allowed b := b = report accept suspend
  live := ⟨_,rfl⟩

/-- Both premises are required, but suspension avoids outright rejection. -/
theorem suspension :
    Ought pending (fun b => Accepts b reasons) ∧
    WideNegative pending reasons (atom alarm) ∧ ¬Wide pending reasons (atom alarm) := by
  have fixed : Ought pending (fun b => Accepts b reasons) := by
    rintro b rfl
    simp [Accepts,reasons,report]
  refine ⟨fixed,?_,?_⟩
  · rintro _ b rfl _
    exact fun h => Attitude.noConfusion h
  intro h
  exact Attitude.noConfusion (detachment (modus_ponens _ _) h fixed _ rfl)

end Alarm

/-- The consequences of imposing Co+ for every conclusion of a single
inconsistent pair. Nonempty permitted profiles ensure a real demand. -/
theorem inconsistent {m : Assessment A} {p : Formula A}
    (beliefs : Accepts m.actual [p,neg p]) (rule : ∀ c, Narrow m [p,neg p] c) :
    Ought m (fun b => ∀ c, b c = accept) := by
  intro b allowed c
  refine rule c ?_ beliefs b allowed
  intro v h
  have pos := h p (by simp)
  have opp := h (neg p) (by simp)
  simp [truth,pos] at opp

/-- Permitting all profiles induced by valuations enforces every instance
of Wo+. It remains possible for the actual agent to be inconsistent. -/
def settled (v : A → Bool) : Profile A :=
  fun p => if truth v p then accept else reject

def coherent (current : Profile A) : Assessment A where
  actual := current
  allowed b := ∃ v, b = settled v
  live := ⟨_,fun _ => false,rfl⟩

theorem settled_wide (current : Profile A) (ps : List (Formula A)) (c : Formula A) :
    Wide (coherent current) ps c := by
  rintro valid b ⟨v,rfl⟩ h
  have t : truth v c = true := by
    apply valid
    intro p hp
    have k := h p hp
    cases e : truth v p
    · simp [settled,e] at k
    · rfl
  simp [settled,t]

/-- Even when both the report and its negation are accepted, the wide
principle for all arguments leaves the alarm undecided. Co+ would force it. -/
theorem alarm_conflict :
    ∃ m : Assessment Alarm.Signal,
      Accepts m.actual [atom .sensor,neg (atom .sensor)] ∧
      (∀ ps c, Wide m ps c) ∧
      ¬Ought m (fun b => b (atom .alarm) = accept) ∧
      ¬Ought m (fun b => b (atom .alarm) = reject) ∧
      ¬(∀ c, Narrow m [atom .sensor,neg (atom .sensor)] c) := by
  let current : Profile Alarm.Signal := fun p => match p with
    | atom .sensor | neg (atom .sensor) => accept
    | _ => suspend
  have pair : Accepts current [atom .sensor,neg (atom .sensor)] := by
    simp [Accepts,current]
  refine ⟨coherent current,pair,settled_wide current,?_,?_,?_⟩
  · intro h
    exact Attitude.noConfusion (h _ ⟨fun _ => false,rfl⟩)
  · intro h
    exact Attitude.noConfusion (h _ ⟨fun _ => true,rfl⟩)
  intro rule
  have all := inconsistent (m := coherent current) pair rule
  exact Attitude.noConfusion (all _ ⟨fun _ => false,rfl⟩ (atom .alarm))

end Philosophy.Logic.Studies.Norms
end
