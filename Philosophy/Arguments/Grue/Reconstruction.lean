module

public import Std

/-!
# Goodman — Grue

Should a rule for predicting an emerald’s colour be neutral between green and grue now, or
judged by what it eventually learns?
-/

@[expose] public section
namespace Philosophy.Arguments.Grue

namespace Reconstruction

/- The domain consists of emeralds. 'early e' means that e was examined
   before the cutoff, even if e is now being examined for a second time. -/
variable {E : Type}

def OnSample (early a b : E → Bool) : Prop := ∀ i, early i = true → a i = b i

def recode (early a : E → Bool) (i : E) : Bool :=
  if early i then a i else !(a i)

def green (_ : E) : Bool := true

theorem grue (early a : E → Bool) (i : E) :
    recode early a i = true ↔
      (early i = true ∧ a i = true) ∨ (early i = false ∧ a i = false) := by
  cases h : early i <;> cases k : a i <;> simp [recode, h, k]

theorem definitional_symmetry (early a : E → Bool) :
    recode early (recode early a) = a := by
  funext i
  cases h : early i <;> simp [recode, h]

theorem invisible (early a : E → Bool) : OnSample early a (recode early a) := by
  intro i h
  simp [recode, h]

/-- Positive-instance coverage of a sample, with a nonempty sample. -/
def Supports (early a law : E → Bool) : Prop :=
  (∃ e, early e = true) ∧ OnSample early a law

theorem equal_fit (early a : E → Bool) :
    Supports early a green ↔ Supports early a (recode early green) := by
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    exact (h i hi).trans (invisible early green i hi)
  · intro h i hi
    exact (h i hi).trans (invisible early green i hi).symm

theorem disagree_iff (early a : E → Bool) (i : E) :
    a i ≠ recode early a i ↔ early i = false := by
  cases h : early i <;> cases k : a i <;> simp [recode, h, k]

/-- A rule may use the full stream as input, but its output must be
    insensitive to all unexamined values. The output can encode a
    verdict, a set of guesses, or an integer weight. -/
def SampleOnly {A : Type} (early : E → Bool) (rule : (E → Bool) → A) :=
  ∀ a b, OnSample early a b → rule a = rule b

def Neutral {A : Type} (early : E → Bool) (swap : A → A) (rule : (E → Bool) → A) :=
  ∀ a, rule (recode early a) = swap (rule a)

theorem fixed_point_iff {A : Type} {early : E → Bool} {rule : (E → Bool) → A}
    (uses : SampleOnly early rule) (swap : A → A) :
    Neutral early swap rule ↔ ∀ a, rule a = swap (rule a) := by
  constructor
  · intro symm a
    exact (uses _ _ (invisible early a)).trans (symm a)
  · intro fixed a
    exact (uses _ _ (invisible early a)).symm.trans (fixed a)

/-- Determinate output at a *fresh* case must reverse its colour code
    under the exchange. Without the fresh-case condition there is no such demand. -/
theorem no_neutral_prediction {early : E → Bool} (i : E) (fresh : early i = false)
    (rule : (E → Bool) → E → Bool) (uses : SampleOnly early rule) :
    ¬ Neutral early (recode early) rule := by
  intro h
  have fixed := ((fixed_point_iff uses _).mp h) green
  exact ((disagree_iff early (rule green) i).mpr fresh) (congrFun fixed i)

def reverseVote : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

theorem abstention_iff {early : E → Bool} {rule : (E → Bool) → Option Bool}
    (uses : SampleOnly early rule) :
    Neutral early reverseVote rule ↔ ∀ a, rule a = none := by
  rw [fixed_point_iff uses]
  constructor
  · intro fixed a
    have h := fixed a
    cases ha : rule a with
    | none => rfl
    | some b => rw [ha] at h; cases b <;> cases h
  · intro h a
    rw [h]
    rfl

def oddsSwap (p : Nat × Nat) := (p.2, p.1)

theorem equal_weights_iff {early : E → Bool} {rule : (E → Bool) → Nat × Nat}
    (uses : SampleOnly early rule) :
    Neutral early oddsSwap rule ↔ ∀ a, (rule a).1 = (rule a).2 := by
  rw [fixed_point_iff uses]
  exact ⟨fun h a => congrArg Prod.fst (h a),
    fun h a => Prod.ext (h a) (h a).symm⟩

/-- In a tie on observed coverage, a difference in histories of
    projection breaks the symmetry. Treating those histories as data
    whose labels move with the candidates preserves covariance. -/
def favour (past : Nat × Nat) : Option Bool :=
  if past.1 = past.2 then none else some (decide (past.2 < past.1))

theorem project_history (a b : Nat) :
    favour (b, a) = reverseVote (favour (a, b)) ∧
    (favour (a, b) = some true ↔ b < a) := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · simp [favour, Nat.ne_of_lt h, (Nat.ne_of_lt h).symm, h, Nat.not_lt.mpr (Nat.le_of_lt h), reverseVote]
  · subst b
    simp [favour, reverseVote]
  · simp [favour, Nat.ne_of_lt h, (Nat.ne_of_lt h).symm, h, Nat.not_lt.mpr (Nat.le_of_lt h), reverseVote]

/- An infinite sequence now lists *first* examinations in order,
   numbered from zero. Each element represents a distinct emerald. -/
abbrev Stream := Nat → Bool
abbrev Rule := Nat → Stream → Stream

def before (n i : Nat) := decide (i < n)
def switch (t : Nat) : Stream := recode (before t) green
def classOne (s : Stream) : Prop := s = green ∨ ∃ t, s = switch t

theorem switch_eq (t i : Nat) : switch t i = decide (i < t) := by
  simp [switch, recode, green, before]

def Causal (r : Rule) := ∀ n, SampleOnly (before n) (r n)
def Learns (r : Rule) (P : Stream → Prop) :=
  ∀ s, P s → ∃ n, ∀ k, n ≤ k → r k s = s

def persist : Rule := fun n s i =>
  if i < n then s i else if n = 0 then true else s (n - 1)

def chase : Rule := fun n s i => if i < n then s i else false

theorem causal_persist : Causal persist := by
  intro n a b h
  funext i
  unfold persist
  split
  · exact h _ (decide_eq_true ‹i < n›)
  · split
    · rfl
    · exact h _ (decide_eq_true (by omega : n - 1 < n))

theorem causal_chase : Causal chase := by
  intro n a b h
  funext i
  unfold chase
  split
  · exact h _ (decide_eq_true ‹i < n›)
  · rfl

theorem fit_history (n : Nat) (s : Stream) :
    OnSample (before n) s (persist n s) ∧ OnSample (before n) s (chase n s) := by
  constructor <;> intro i h <;> have hi : i < n := of_decide_eq_true h <;>
    simp [persist, chase, hi]

/-- Exact criterion for persistence to identify a single sequence. -/
theorem persist_iff (s : Stream) :
    (∃ n, ∀ k, n ≤ k → persist k s = s) ↔
    ∃ n, ∀ k, n ≤ k → s k = s n := by
  constructor
  · rintro ⟨n, eventually⟩
    refine ⟨n, fun k hk => ?_⟩
    have h := eventually n (Nat.le_refl _)
    have a := congrFun h k
    have b := congrFun h n
    simp only [persist, ite_eq_right (Nat.not_lt.mpr hk), ite_eq_right (Nat.lt_irrefl n)] at a b
    exact a.symm.trans b
  · rintro ⟨n, stable⟩
    refine ⟨n+1, fun k hk => ?_⟩
    funext i
    unfold persist
    split
    · rfl
    · rw [ite_eq_right (by omega : k ≠ 0)]
      exact (stable _ (by omega)).trans (stable i (by omega)).symm

theorem eventual_learning : Causal persist ∧ Learns persist classOne ∧
    Causal chase ∧ ¬ Learns chase classOne := by
  refine ⟨causal_persist, ?_, causal_chase, ?_⟩
  · intro s h
    apply (persist_iff s).mpr
    rcases h with rfl | ⟨t, rfl⟩
    · exact ⟨0, fun _ _ => rfl⟩
    · refine ⟨t, fun k hk => ?_⟩
      simp [switch_eq, Nat.not_lt.mpr hk]
  · intro learns
    obtain ⟨n, settles⟩ := learns green (.inl rfl)
    have fail := congrFun (settles n (Nat.le_refl _)) n
    simp [chase, green] at fail

/-- Any fixed deadline can be defeated by the switch at that deadline. -/
theorem no_deadline (r : Rule) (uses : Causal r) (n : Nat) :
    ∃ s, classOne s ∧ r n s ≠ s := by
  by_cases h : r n green = green
  · refine ⟨switch n, .inr ⟨n, rfl⟩, fun yes => ?_⟩
    have eq : green = switch n :=
      h.symm.trans ((uses n _ _ (invisible (before n) green)).trans yes)
    have bad := congrFun eq n
    simp [green, switch_eq] at bad
  · exact ⟨green, .inl rfl, h⟩

/-- A successful method can favour any finite number of gruesome
    predictions first. Convergence by itself does not dictate today's answer. -/
def delay (k : Nat) : Rule := fun n => if n ≤ k then chase n else persist n

theorem rival_today (k : Nat) :
    Causal (delay k) ∧ Learns (delay k) classOne ∧
    delay k k green k ≠ persist k green k := by
  constructor
  · intro n
    unfold delay
    split
    · exact causal_chase n
    · exact causal_persist n
  constructor
  · intro s h
    obtain ⟨n, good⟩ := eventual_learning.2.1 s h
    refine ⟨n+k+1, fun i hi => ?_⟩
    rw [delay, ite_eq_right (by omega : ¬ i ≤ k)]
    exact good i (by omega)
  · simp [delay, persist, chase, green]

/-- Passive change of coordinates. Translate inputs, possible laws,
    and outputs together. This differs from holding a rule fixed. -/
def transport (mask : Stream) (r : Rule) : Rule := fun n s =>
  recode mask (r n (recode mask s))

theorem transport_causal (mask : Stream) (r : Rule) (uses : Causal r) :
    Causal (transport mask r) := by
  intro n a b same
  apply congrArg (recode mask)
  apply uses n
  intro i hi
  simp only [recode, same i hi]

theorem transport_iff (mask : Stream) (r : Rule) (P : Stream → Prop) :
    Learns (transport mask r) (fun s => P (recode mask s)) ↔ Learns r P := by
  constructor
  · intro translated s hs
    obtain ⟨n, good⟩ := translated (recode mask s) (by
      simp only [definitional_symmetry, hs])
    refine ⟨n, fun i hi => ?_⟩
    have eq := congrArg (recode mask) (good i hi)
    simp only [transport, definitional_symmetry] at eq
    exact eq
  · intro h s hs
    obtain ⟨n, good⟩ := h _ hs
    refine ⟨n, fun i hi => ?_⟩
    rw [transport, good i hi, definitional_symmetry]

/-- The background restriction matters. Construct the response stream
    recursively, changing only the as-yet unobserved next emerald. -/
def run (r : Rule) : Nat → Stream
  | 0 => green
  | k + 1 => fun i => if i = k then !(r k (run r k) k) else run r k i

def diagonal (r : Rule) : Stream := fun i => run r (i+1) i

theorem stable_prefix (r : Rule) (n : Nat) :
    OnSample (before n) (run r n) (diagonal r) := by
  induction n with
  | zero =>
    intro i hi
    simp [before] at hi
  | succ k ih =>
    intro i hi
    have bound : i < k+1 := of_decide_eq_true hi
    by_cases eq : i = k
    · subst i
      rfl
    · simp only [run, ite_eq_right eq]
      exact ih i (decide_eq_true (by omega : i < k))

theorem unbounded_class (r : Rule) (uses : Causal r) :
    (∀ n, r n (diagonal r) n ≠ diagonal r n) ∧ ¬ Learns r (fun _ => True) := by
  have never (n) : r n (diagonal r) n ≠ diagonal r n := by
    have same := uses n _ _ (stable_prefix r n)
    rw [← same]
    unfold diagonal
    simp only [run, ite_true]
    cases r n (run r n) n <;> decide
  refine ⟨never, fun learns => ?_⟩
  obtain ⟨n, settled⟩ := learns (diagonal r) True.intro
  exact never n (congrFun (settled n (Nat.le_refl n)) n)

theorem emeralds :
    Supports (before 3) green green ∧ Supports (before 3) green (switch 3) ∧
    switch 3 3 = false ∧ persist 3 green 3 = true ∧ chase 3 green 3 = false := by
  have fit : Supports (before 3) green green :=
    ⟨⟨0, rfl⟩, fun _ _ => rfl⟩
  exact ⟨fit, (equal_fit _ _).mp fit, rfl, rfl, rfl⟩

end Reconstruction

end Philosophy.Arguments.Grue
end
