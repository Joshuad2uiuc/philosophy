module

public import Std

/-!
# Thomson — The violinist

Does the violinist’s right to life entitle him to continued use of a stranger’s kidneys after a
forced connection?
-/

@[expose] public section
namespace Philosophy.Arguments.Violinist

namespace Reconstruction

/- We consider only the host's choice, with the dependent already a
   person. Time measures burden. A handoff uses an available alternative
   means of support. An additional lethal step is a separate choice. -/
structure Plan where
  hours : Nat
  additionalHarm : Bool
  handoff : Bool

def stopAfter (n : Nat) : Plan := ⟨n, false, true⟩
def release := stopAfter 0

inductive Event where
  | imposed
  | allow
  | retract
  | undertake (hours : Nat)
  | waive

structure Account where
  leave : Bool
  owed : Nat

def revise (a : Account) : Event → Account
  | .imposed => a
  | .allow => {a with leave := true}
  | .retract => {a with leave := false}
  | .undertake n => ⟨true, max a.owed n⟩
  | .waive => {a with owed := 0}

def ledger (events : List Event) := events.foldl revise ⟨false, 0⟩

theorem ledger_step (events : List Event) (e : Event) :
    ledger (events ++ [e]) = revise (ledger events) e := by
  simp [ledger, List.foldl_append]

/-- Mere leave for use is revocable. A valid undertaking persists
    until released by the beneficiary. -/
theorem leave_and_title (events : List Event) (n : Nat) :
    (ledger (events ++ [.allow])).owed = (ledger events).owed ∧
    (ledger (events ++ [.imposed])).owed = (ledger events).owed ∧
    (ledger (events ++ [.undertake n, .retract])).owed = max (ledger events).owed n ∧
    (ledger (events ++ [.undertake n, .waive])).owed = 0 := by
  simp [ledger, List.foldl_append, revise]

structure Situation where
  need : Nat
  backup : Bool
  events : List Event
  specialRelation : Bool

structure Policy where
  absolute : Bool
  roleObliges : Bool
  modestCost : Nat

variable (p : Policy) (s : Situation)

/-- Physical outcomes, held fixed when the account of justice changes. -/
def Saved (a : Plan) : Prop :=
  a.additionalHarm = false ∧ ((s.backup = true ∧ a.handoff = true) ∨ s.need ≤ a.hours)

def Feasible (a : Plan) := a.hours ≤ s.need

/-- The limited right bars independent lethal acts and loss of life
    avoidable without increasing the cost to the host. The absolute
    reading also compares plans costing *more* to the host. -/
def LifeDuty (a : Plan) :=
  a.additionalHarm = false ∧
  ∀ b, Feasible s b → Saved s b →
    (b.hours ≤ a.hours ∨ p.absolute = true) → Saved s a

def title := if p.roleObliges && s.specialRelation then s.need
  else min s.need (ledger s.events).owed

def Respects (a : Plan) := Feasible s a ∧ title p s ≤ a.hours ∧ LifeDuty p s a

/-- A claim against this host is a constraint common to all plans
    that meet the obligations owed to the dependent. -/
def Claim (Q : Plan → Prop) := ∀ a, Respects p s a → Q a

def Aid (a : Plan) := s.need ≤ p.modestCost → Saved s a
def Allowed (a : Plan) := Respects p s a ∧ Aid p s a
def Ought (Q : Plan → Prop) := ∀ a, Allowed p s a → Q a
def Use (n : Nat) (a : Plan) := n ≤ a.hours

theorem can_save : Feasible s (stopAfter s.need) ∧ Saved s (stopAfter s.need) :=
  ⟨Nat.le_refl _, rfl, .inr (Nat.le_refl _)⟩

/-- Avoiding independent harm and using a costless handoff if one
    exists while further support is needed. -/
def SafeMethod (a : Plan) :=
  a.additionalHarm = false ∧
  (s.backup = true → a.handoff = true ∨ s.need ≤ a.hours)

theorem ordinary_safe (n : Nat) : SafeMethod s (stopAfter n) :=
  ⟨rfl, fun _ => .inl rfl⟩

theorem life_iff (a : Plan) :
    LifeDuty p s a ↔ SafeMethod s a ∧ (p.absolute = true → Saved s a) := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_⟩, fun strict => h.2 _ (can_save s).1 (can_save s).2 (.inr strict)⟩
    intro backup
    have safe := h.2 release (Nat.zero_le _) ⟨rfl, .inl ⟨backup, rfl⟩⟩ (.inl (Nat.zero_le _))
    exact safe.2.imp (fun hp => hp.2) id
  · rintro ⟨⟨safe, transfer⟩, strict⟩
    refine ⟨safe, ?_⟩
    rintro b _ ⟨_, backup | time⟩ (low | all)
    · exact ⟨safe, (transfer backup.1).imp (fun act => ⟨backup.1, act⟩) id⟩
    · exact strict all
    · exact ⟨safe, .inr (Nat.le_trans time low)⟩
    · exact strict all

theorem title_bound : title p s ≤ s.need := by
  unfold title
  split <;> omega

def directedMinimum :=
  if p.absolute && !s.backup then s.need else title p s

def moralMinimum :=
  if decide (s.need ≤ p.modestCost) && !s.backup then s.need else directedMinimum p s

theorem minima :
    title p s ≤ directedMinimum p s ∧ directedMinimum p s ≤ moralMinimum p s ∧
    moralMinimum p s ≤ s.need := by
  have bound := title_bound p s
  unfold moralMinimum directedMinimum
  split <;> split <;> omega

theorem respects_iff (a : Plan) :
    Respects p s a ↔ SafeMethod s a ∧
      directedMinimum p s ≤ a.hours ∧ a.hours ≤ s.need := by
  have bound := title_bound p s
  unfold Respects Feasible
  rw [life_iff]
  unfold Saved SafeMethod directedMinimum
  cases p.absolute <;> cases s.backup <;> cases a.additionalHarm <;> cases a.handoff <;> simp <;> omega

theorem allowed_iff (a : Plan) :
    Allowed p s a ↔ SafeMethod s a ∧
      moralMinimum p s ≤ a.hours ∧ a.hours ≤ s.need := by
  have bound := Nat.le_trans (minima p s).2.1 (minima p s).2.2
  unfold Allowed Aid
  rw [respects_iff]
  unfold Saved SafeMethod moralMinimum
  cases s.backup <;> cases a.additionalHarm <;> cases a.handoff <;> by_cases h : s.need ≤ p.modestCost <;>
    simp [h] <;> omega

theorem admissible :
    Allowed p s (stopAfter s.need) ∧
    Respects p s (stopAfter (directedMinimum p s)) ∧
    Allowed p s (stopAfter (moralMinimum p s)) := by
  have h := minima p s
  exact ⟨(allowed_iff _ _ _).mpr ⟨ordinary_safe _ _, h.2.2, Nat.le_refl _⟩,
    (respects_iff _ _ _).mpr ⟨ordinary_safe _ _, Nat.le_refl _, Nat.le_trans h.2.1 h.2.2⟩,
    (allowed_iff _ _ _).mpr ⟨ordinary_safe _ _, Nat.le_refl _, h.2.2⟩⟩

theorem claim_iff (n : Nat) : Claim p s (Use n) ↔ n ≤ directedMinimum p s :=
  ⟨fun h => h _ (admissible p s).2.1,
    fun le a h => Nat.le_trans le ((respects_iff p s a).mp h).2.1⟩

theorem ought_iff (n : Nat) : Ought p s (Use n) ↔ n ≤ moralMinimum p s :=
  ⟨fun h => h _ (admissible p s).2.2,
    fun le a h => Nat.le_trans le ((allowed_iff p s a).mp h).2.1⟩

theorem claim_implies_ought (Q : Plan → Prop) :
    Claim p s Q → Ought p s Q := fun h a ok => h a ok.1

theorem aid_without_claim_iff :
    (∃ n, Ought p s (Use n) ∧ ¬ Claim p s (Use n)) ↔
    s.need ≤ p.modestCost ∧ s.backup = false ∧ directedMinimum p s < s.need := by
  have gap : (∃ n, Ought p s (Use n) ∧ ¬ Claim p s (Use n)) ↔
      directedMinimum p s < moralMinimum p s := by
    simp only [ought_iff, claim_iff]
    constructor
    · rintro ⟨n, yes, no⟩
      omega
    · intro less
      exact ⟨_, Nat.le_refl _, Nat.not_le_of_lt less⟩
  rw [gap]
  unfold moralMinimum
  cases s.backup <;> by_cases tiny : s.need ≤ p.modestCost <;>
    simp [tiny]

/-- All differences between withdrawal verdicts must change at least
    one of these grounds when aid is necessary and some time is left. -/
theorem fatal_release_iff (need : 0 < s.need) (alone : s.backup = false) :
    Allowed p s release ↔
    p.absolute = false ∧ (p.roleObliges = false ∨ s.specialRelation = false) ∧
    (ledger s.events).owed = 0 ∧ p.modestCost < s.need := by
  rw [allowed_iff]
  unfold release stopAfter SafeMethod moralMinimum directedMinimum title
  cases p.absolute <;> cases p.roleObliges <;> cases s.specialRelation <;>
    by_cases h : s.need ≤ p.modestCost <;>
    simp [alone, h] <;> omega

/-- A person can hold a genuine claim even in the absence
    of a positive claim to a single hour of use. -/
theorem basic_right (a : Plan) (hurt : a.additionalHarm = true) :
    Claim p s (LifeDuty p s) ∧ ¬ Respects p s a :=
  ⟨fun _ h => h.2.2, fun h => Bool.noConfusion (hurt.symm.trans h.2.2.1)⟩

def qualified : Policy := ⟨false, false, 1⟩
def stringent : Policy := {qualified with absolute := true}
def family : Policy := {qualified with roleObliges := true}
def involuntary (n : Nat) : Situation := ⟨n, false, [.imposed], false⟩

theorem violinist (n : Nat) (long : 1 < n) :
    Claim qualified (involuntary n) (LifeDuty qualified (involuntary n)) ∧
    ¬ Claim qualified (involuntary n) (Use 1) ∧
    Allowed qualified (involuntary n) release ∧
    ¬ Saved (involuntary n) release ∧
    ¬ Allowed qualified (involuntary n) ⟨0, true, true⟩ ∧
    Allowed qualified (involuntary n) (stopAfter n) := by
  have pos : 0 < (involuntary n).need := Nat.lt_trans (by decide : 0 < 1) long
  refine ⟨fun _ h => h.2.2, ?_, (fatal_release_iff _ _ pos rfl).mpr
    ⟨rfl, .inl rfl, rfl, long⟩, ?_, ?_, (admissible _ _).1⟩
  · rw [claim_iff]
    simp [directedMinimum, qualified, title, involuntary, ledger, revise]
  · rintro ⟨_, ⟨e, _⟩ | e⟩
    · cases e
    · exact Nat.not_le_of_lt pos e
  · exact fun h => (basic_right qualified (involuntary n) _ rfl).2 h.1

theorem absolute_reply (n : Nat) (pos : 0 < n) :
    Claim stringent (involuntary n) (Use n) ∧ ¬ Allowed stringent (involuntary n) release := by
  refine ⟨(claim_iff _ _ _).mpr (Nat.le_refl _), ?_⟩
  exact fun ok => Bool.noConfusion (((fatal_release_iff _ _ pos rfl).mp ok).1)

theorem one_hour :
    Ought qualified (involuntary 1) (Use 1) ∧
    ¬ Claim qualified (involuntary 1) (Use 1) ∧
    Respects qualified (involuntary 1) release ∧ ¬ Allowed qualified (involuntary 1) release := by
  refine ⟨(ought_iff _ _ _).mpr (Nat.le_refl _), ?_, ?_, ?_⟩
  · rw [claim_iff]
    exact (by decide : ¬ 1 ≤ 0)
  · exact (respects_iff _ _ _).mpr ⟨ordinary_safe _ _, Nat.le_refl _, Nat.zero_le _⟩
  · exact fun ok => (Nat.lt_irrefl 1) (((fatal_release_iff _ _ (by decide : 0 < 1) rfl).mp ok).2.2.2)

def voluntary (events : List Event) : Situation := {involuntary 9 with events := events}

theorem permission_and_commitment :
    (ledger [.allow]).leave = true ∧
    Allowed qualified (voluntary [.allow]) release ∧
    Claim qualified (voluntary [.undertake 4, .retract]) (Use 4) ∧
    ¬ Claim qualified (voluntary [.undertake 4, .retract]) (Use 5) ∧
    Allowed qualified (voluntary [.undertake 4, .waive]) release := by
  simp only [allowed_iff, claim_iff, SafeMethod]
  decide

def relationCase := {involuntary 9 with specialRelation := true}

theorem special_duty :
    Allowed qualified relationCase release ∧
    Claim family relationCase (Use 9) ∧ ¬ Allowed family relationCase release := by
  simp only [allowed_iff, claim_iff, SafeMethod]
  decide

def replacement := {involuntary 9 with backup := true}

theorem separation :
    Allowed stringent replacement release ∧ Saved replacement release ∧
    ¬ Claim stringent replacement (Use 1) ∧
    ¬ Allowed stringent replacement ⟨0, true, true⟩ := by
  simp only [allowed_iff, claim_iff, SafeMethod, Saved]
  decide

/-- The limited right rules out neglecting the free alternative
    even when the duration, action type and absence of a pledge agree. -/
theorem handoff :
    Allowed qualified replacement release ∧
    ¬ Respects qualified replacement ⟨0, false, false⟩ ∧
    ¬ Saved replacement ⟨0, false, false⟩ ∧
    Allowed qualified (involuntary 9) ⟨0, false, false⟩ := by
  simp only [allowed_iff, respects_iff, SafeMethod, Saved]
  decide

end Reconstruction

end Philosophy.Arguments.Violinist
end
