module

public import Philosophy.Arguments.Violinist.Reconstruction

/-!
# Thomson — The violinist

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Violinist

/-!
## Alternative premises

Does the last hour of prolonged involuntary support count as a fresh modest rescue?
-/

namespace Alternatives
open Reconstruction

def spent (elapsed : Nat) : Policy := { qualified with modestCost := 1 - elapsed }

def sliced (n : Nat) := ∀ t : Nat, t < n → Ought qualified (involuntary 1) (Use 1)

theorem slicing (n : Nat) (h : 1 < n) :
    sliced n ∧ Allowed qualified (involuntary n) release ∧
    ¬ Saved (involuntary n) (stopAfter 1) := by
  refine ⟨fun _ _ => one_hour.1, (violinist n h).2.2.1, ?_⟩
  rintro ⟨_,⟨bad,_⟩ | good⟩
  · cases bad
  · exact Nat.not_le_of_lt h good

theorem remaining (n t : Nat) (before : t < n) :
    Ought qualified (involuntary (n-t)) (Use 1) ↔ t+1 = n := by
  rw [ought_iff]
  simp [moralMinimum, directedMinimum, title, qualified, involuntary, ledger, revise]
  split <;> omega

theorem cumulative (n t : Nat) (before : t < n) :
    Ought (spent t) (involuntary (n-t)) (Use 1) ↔ n = 1 := by
  rw [ought_iff]
  simp [moralMinimum, directedMinimum, title, spent, qualified, involuntary, ledger, revise]
  split <;> omega

theorem last_hour (elapsed : Nat) (h : 0 < elapsed) :
    ¬ Allowed qualified (involuntary 1) release ∧
    Allowed (spent elapsed) (involuntary 1) release ∧
    ¬ Claim qualified (involuntary 1) (Use 1) ∧
    ¬ Claim (spent elapsed) (involuntary 1) (Use 1) ∧
    Allowed (spent elapsed) (involuntary 1) (stopAfter 1) := by
  have h0 : 1-elapsed = 0 := by omega
  refine ⟨one_hour.2.2.2, ?_, one_hour.2.1, ?_, (admissible _ _).1⟩
  · apply (allowed_iff _ _ _).mpr
    refine ⟨ordinary_safe _ _, ?_, Nat.zero_le _⟩
    simp [moralMinimum, directedMinimum, title, spent, h0, qualified, involuntary, ledger, revise, release, stopAfter]
  · rw [claim_iff]
    simp [directedMinimum, title, spent, qualified, involuntary, ledger, revise]

end Alternatives

/-!
## Boundary case

When can a promise of rescue require fewer hours than a promise of personal support?
-/

namespace Boundary
open Reconstruction
inductive Word where | none | rescue | personal

def savedBy (n k : Nat) (a : Plan) :=
  a.additionalHarm = false ∧ (n ≤ a.hours ∨ (k ≤ a.hours ∧ a.handoff = true))

def owed (n k : Nat) (word : Word) (a : Plan) :=
  a.hours ≤ n ∧ a.additionalHarm = false ∧
  (k ≤ a.hours → savedBy n k a) ∧
  match word with
  | .none => True
  | .rescue => savedBy n k a
  | .personal => n ≤ a.hours

def lower (n k : Nat) : Word → Nat
  | .none => 0
  | .rescue => k
  | .personal => n

theorem minimum (n k : Nat) (hk : k ≤ n) (word : Word) :
    owed n k word (stopAfter (lower n k word)) ∧
    ∀ a, owed n k word a → lower n k word ≤ a.hours := by
  constructor
  · cases word <;> simp [owed, lower, savedBy, stopAfter, hk]
    exact Or.inr
  · intro a h
    obtain ⟨_,_,_,t⟩ := h
    cases word with
    | none => exact Nat.zero_le _
    | personal => exact t
    | rescue => exact t.2.elim (Nat.le_trans hk) And.left

theorem directed (n k : Nat) (hk : k ≤ n) (word : Word) (t : Nat) :
    (∀ a, owed n k word a → Use t a) ↔ t ≤ lower n k word :=
  ⟨fun h => h _ (minimum n k hk word).1,
    fun bound a h => Nat.le_trans bound ((minimum n k hk word).2 a h)⟩

theorem endpoints (n : Nat) (a : Plan) :
    (owed n n .rescue a ↔ owed n n .personal a) ∧
    (owed n 0 .rescue a ↔ owed n 0 .none a) := by
  simp [owed, savedBy]
  grind

theorem delayed (n k : Nat) (pos : 0 < k) (early : k < n) :
    owed n k .none release ∧ ¬ owed n k .rescue release ∧
    owed n k .rescue (stopAfter k) ∧ ¬ owed n k .personal (stopAfter k) ∧
    (∀ a, owed n k .rescue a → savedBy n k a) := by
  have h := Nat.le_of_lt early
  exact ⟨(minimum n k h .none).1,
    fun o => Nat.not_le_of_lt pos ((minimum n k h .rescue).2 _ o),
    (minimum n k h .rescue).1,
    fun o => Nat.not_le_of_lt early ((minimum n k h .personal).2 _ o),
    fun _ o => o.2.2.2⟩

theorem original (n : Nat) (a : Plan) :
    owed n n .none a ↔ Respects qualified (involuntary n) a := by
  rw [respects_iff]
  simp [owed,savedBy,SafeMethod,directedMinimum,qualified,involuntary,title,ledger,revise]
  grind

def modest (n k bill : Nat) (a : Plan) :=
  owed n k .none a ∧ (bill ≤ 1 → savedBy n k a)

theorem one_hour (n : Nat) (long : 1 < n) :
    modest n 1 n release ∧ ¬ modest n 1 1 release ∧
    modest n 1 1 (stopAfter 1) ∧
    (∀ a, modest n 1 1 a → Use 1 a) ∧ ¬ (∀ a, owed n 1 .none a → Use 1 a) := by
  have d := delayed n 1 (by decide) long
  refine ⟨⟨d.1,fun h => False.elim (Nat.not_le_of_lt long h)⟩,?_,?_,?_,
    fun h => Nat.not_succ_le_zero 0 (h _ d.1)⟩
  · intro h
    exact d.2.1 ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.2 (by decide)⟩
  · simp [modest, owed, savedBy, stopAfter, Nat.le_of_lt long]
  · intro a h
    exact (h.2 (by decide)).2.elim (Nat.le_trans (Nat.le_of_lt long)) And.left
end Boundary

/-!
## Related arguments

Does a moral requirement to give someone one harmless hour give that person a right against the
host?
-/

namespace Exchange
open Reconstruction

-- k is the number of pieces making a half-share, n is the number given.
def divides (k : Nat) (joint : Bool) (n : Nat) :=
  n ≤ 2*k ∧ (joint = true → k ≤ n)
def generous (k : Nat) (joint : Bool) (n : Nat) :=
  divides k joint n ∧ 0 < n
def share (standard : Nat → Prop) (t : Nat) :=
  ∀ n, standard n → t ≤ n

theorem chocolate (k : Nat) (pos : 0 < k) (b : Bool) (t : Nat) :
    (share (divides k b) t ↔ t ≤ if b then k else 0) ∧
    (share (generous k b) t ↔ t ≤ if b then k else 1) ∧
    (∃ n, generous k b n) := by
  cases b
  · have d : divides k false 0 := ⟨by omega, by intro h; cases h⟩
    have g : generous k false 1 := ⟨⟨by omega, by intro h; cases h⟩,by decide⟩
    exact ⟨⟨fun h => h 0 d,fun h n _ => Nat.le_trans h (Nat.zero_le _)⟩,
      ⟨fun h => h 1 g,fun h _ m => Nat.le_trans h m.2⟩,1,g⟩
  · have g : generous k true k := ⟨⟨by omega,fun _ => Nat.le_refl _⟩,pos⟩
    exact ⟨⟨fun h => h _ g.1,fun h _ m => Nat.le_trans h (m.2 rfl)⟩,
      ⟨fun h => h _ g,fun h _ m => Nat.le_trans h (m.1.2 rfl)⟩,k,g⟩

def narrow (p : Policy) (s : Situation) (t : Nat) := Claim p s (Use t)
def wide (p : Policy) (s : Situation) (t : Nat) := Ought p s (Use t)

theorem receiver :
    (wide qualified (involuntary 1) 1 ∧ ¬ narrow qualified (involuntary 1) 1) ∧
    (¬ wide qualified (involuntary 9) 1 ∧ ¬ narrow qualified (involuntary 9) 1) ∧
    (wide stringent (involuntary 9) 9 ∧ narrow stringent (involuntary 9) 9) := by
  have h := violinist 9 (by decide)
  have d := (absolute_reply 9 (by decide)).1
  exact ⟨⟨one_hour.1,one_hour.2.1⟩,⟨fun m => (by decide : ¬ 1 ≤ 0)
    (m _ h.2.2.1),h.2.1⟩,claim_implies_ought _ _ _ d,d⟩

def hour (titleHeld : Bool) :=
  {involuntary 1 with events := if titleHeld then [.undertake 1] else [.imposed]}

theorem transfer (b : Bool) (t : Nat) :
    (share (divides 1 b) t ↔ narrow qualified (hour b) t) ∧
    (share (generous 1 b) t ↔ wide qualified (hour b) t) ∧
    (wide qualified (hour b) 1 ∧ (narrow qualified (hour b) 1 ↔ b = true)) := by
  have c := chocolate 1 (by decide) b t
  unfold narrow wide
  rw [c.1,c.2.1,claim_iff,ought_iff,claim_iff,ought_iff]
  cases b <;> simp [moralMinimum,directedMinimum,qualified,hour,involuntary,title,ledger,revise]

theorem size_control (k : Nat) (h : 1 < k) :
    share (generous k true) k ∧ ¬ share (generous k false) k ∧
    share (generous k false) 1 ∧ ¬ share (divides k false) 1 := by
  have c := chocolate k (by omega)
  simp only [(c true k).2.1,(c false k).2.1,(c false 1).2.1,(c false 1).1]
  simp [Nat.not_le_of_lt h]

def cost (m : Nat) := {qualified with modestCost := m}

-- Both ledgers record the same promise, but standing may be the intermediary's.
-- Beneficiary can cancel only on the first interpretation.
def undertaking (toPatient patientWaives : Bool) : Situation :=
  {involuntary 1 with events := if toPatient && patientWaives then [.undertake 1,.waive]
    else [.undertake 1]}
def againstHost (toPatient patientWaives : Bool) (m : Nat) :=
  toPatient = true ∧ narrow (cost m) (undertaking toPatient patientWaives) 1

theorem standing :
    (∀ m, wide (cost m) (undertaking true false) 1 ∧
      wide (cost m) (undertaking false false) 1 ∧
      againstHost true false m ∧ ¬ againstHost false false m) ∧
    (∀ m, ¬ againstHost true true m ∧
      (Allowed (cost m) (undertaking true true) release ↔ m = 0) ∧
      ¬ Allowed (cost m) (undertaking false true) release) := by
  unfold againstHost narrow wide
  constructor <;> intro m <;> simp only [allowed_iff,claim_iff,ought_iff]
  all_goals simp [SafeMethod,undertaking,involuntary,cost,qualified,moralMinimum,directedMinimum,
      title,ledger,revise,release,stopAfter] <;> split <;> omega

theorem invariant (s : Situation) (record : Nat → Nat → Prop)
    (low : ∀ m t, narrow (cost m) s t → record m t)
    (high : ∀ m t, record m t → wide (cost m) s t)
    (stable : ∀ m n t, record m t → record n t) (m t : Nat) :
    record m t ↔ narrow (cost m) s t := by
  refine ⟨fun h => ?_,low m t⟩
  have a := (ought_iff _ _ _).mp (high 0 t (stable m 0 t h))
  apply (claim_iff _ _ _).mpr
  change t ≤ directedMinimum (cost 0) s
  unfold moralMinimum at a
  split at a
  · rename_i g
    simp [cost] at g
    omega
  · exact a

theorem restricted :
    (∀ m n t, 0 < m → 0 < n →
      (wide (cost m) (involuntary 1) t ↔ wide (cost n) (involuntary 1) t)) ∧
    ¬ narrow (cost 1) (involuntary 1) 1 ∧ wide (cost 1) (involuntary 1) 1 ∧
    ¬ wide (cost 0) (involuntary 1) 1 := by
  refine ⟨?_,one_hour.2.1,one_hour.1,?_⟩
  · intro m n t hm hn
    unfold wide
    rw [ought_iff,ought_iff]
    simp [moralMinimum,involuntary,cost,show 1 ≤ m from hm,show 1 ≤ n from hn]
  · exact fun h => (by decide : ¬ 1 ≤ 0) ((ought_iff _ _ _).mp h)

theorem floor_failure : (∀ m, ¬ againstHost false false m) ∧
    (∀ m, narrow (cost m) (undertaking false false) 1 ∧
      Allowed (cost m) (undertaking false false) (stopAfter 1)) :=
  ⟨fun m => (standing.1 m).2.2.2, fun _m =>
    ⟨(claim_iff _ _ _).mpr (Nat.le_refl _),(admissible _ _).1⟩⟩

-- Normalize external costs to hours of aid-equivalent work.
def burden (effort : Nat) (s : Situation) (a : Plan) :=
  Respects qualified s a ∧ (effort ≤ qualified.modestCost → Saved s a)

theorem distance (b : Bool) (effort : Nat) :
    ((∀ a, burden effort (hour b) a → Use 1 a) ↔ b = true ∨ effort ≤ 1) ∧
    (narrow qualified (hour b) 1 ↔ b = true) ∧
    burden effort (hour b) (stopAfter 1) := by
  have titleTest := (transfer b 1).2.2.2
  have ex := can_save (hour b)
  refine ⟨?_, titleTest, (admissible _ _).1.1, fun _ => ex.2⟩
  constructor
  · intro h
    by_cases e : effort ≤ 1
    · exact .inr e
    · exact .inl (titleTest.mp (fun a ok => h a ⟨ok,fun m => (e m).elim⟩))
  · rintro (r | e) a h
    · exact titleTest.mpr r a h.1
    · have k := (h.2 e).2
      simpa [hour,involuntary,Use] using k
end Exchange

end Philosophy.Arguments.Violinist
end
