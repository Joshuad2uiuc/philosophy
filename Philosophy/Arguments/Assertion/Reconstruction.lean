module

public import Std

/-!
# Heidegger — Assertion and practical interpretation

If a carpenter’s tool choices and reports always agree, can we tell which supports the other?
-/

@[expose] public section
namespace Philosophy.Arguments.Assertion

namespace Reconstruction

/- The same user's two tasks can set different upper limits for the same
   tool. This is a model of "too heavy", with all other demands held fixed. -/
structure Job where
  weight : Nat
  limit : Nat
  deriving DecidableEq

def correct (q : Job) (useIt : Bool) : Prop :=
  if useIt then q.weight ≤ q.limit else q.limit < q.weight

def rich (q : Job) : Bool := decide (q.weight ≤ q.limit)

theorem rich_exact (q : Job) (b : Bool) : correct q b ↔ rich q = b := by
  cases b <;> simp [correct, rich]

def framing : Job := ⟨3, 4⟩
def trim : Job := ⟨3, 2⟩

theorem context :
    correct framing true ∧ correct trim false ∧
    ¬ ∃ isolated : Nat → Bool, ∀ q, correct q (isolated q.weight) := by
  refine ⟨by simp [correct, framing], by simp [correct, trim], ?_⟩
  rintro ⟨isolated, works⟩
  have a := (rich_exact _ _).mp (works framing)
  have b := (rich_exact _ _).mp (works trim)
  have bad : true = false := a.trans b.symm
  cases bad

inductive Mode where
  | handle | assertFit
  deriving DecidableEq
open Mode

def opposite : Mode → Mode
  | handle => assertFit
  | assertFit => handle

abbrev Basis := Mode → Job → Bool → Prop

def honest (B : Basis) : Prop := ∀ m q b, B m q b → correct q b

/-- Success transfers to a lighter tool with a more generous limit.
    Failure transfers in the opposite direction. -/
def comparison (q r : Job) (b : Bool) : Prop :=
  if b then r.weight ≤ q.weight ∧ q.limit ≤ r.limit
  else q.weight ≤ r.weight ∧ r.limit ≤ q.limit

theorem carry {q r : Job} {b : Bool} (ok : correct q b) (move : comparison q r b) :
    correct r b := by
  cases b <;> simp [correct, comparison] at * <;> omega

theorem compose {p q r : Job} {b : Bool}
    (a : comparison p q b) (d : comparison q r b) : comparison p r b := by
  cases b <;> simp [comparison] at * <;> omega

/-- A primitive discrimination can be used in its own mode. The two
    cross-mode rules model articulation and acting on a report. With the
    link cut, comparison within a mode continues to work. -/
inductive Reach (linked : Bool) (B : Basis) : Mode → Job → Bool → Prop where
  | start {m q b} : B m q b → Reach linked B m q b
  | extend {m q r b} : Reach linked B m q b → comparison q r b → Reach linked B m r b
  | articulate {q b} : linked = true → Reach linked B handle q b → Reach linked B assertFit q b
  | follow {q b} : linked = true → Reach linked B assertFit q b → Reach linked B handle q b

theorem normal_form {B : Basis} {linked : Bool} {m : Mode} {q : Job} {b : Bool} :
    Reach linked B m q b ↔
      ∃ s p, B s p b ∧ comparison p q b ∧ (s = m ∨ linked = true) := by
  constructor
  · intro ready
    induction ready with
    | start seed =>
      exact ⟨_, _, seed, by cases b <;> simp [comparison], .inl rfl⟩
    | extend _ move ih =>
      obtain ⟨s, p, seed, prior, link⟩ := ih
      exact ⟨s, p, seed, compose prior move, link⟩
    | articulate ok _ ih | follow ok _ ih =>
      obtain ⟨s, p, seed, prior, _⟩ := ih
      exact ⟨s, p, seed, prior, .inr ok⟩
  · rintro ⟨s, p, seed, move, link⟩
    have reached := Reach.extend (linked := linked) (.start seed) move
    rcases link with rfl | ok
    · exact reached
    · cases s <;> cases m
      · exact reached
      · exact .articulate ok reached
      · exact .follow ok reached
      · exact reached

theorem sound {B : Basis} (basic : honest B) {linked : Bool} {m : Mode} {q : Job} {b : Bool}
    (proof : Reach linked B m q b) : correct q b := by
  obtain ⟨s, p, seed, move, _⟩ := normal_form.mp proof
  exact carry (basic _ _ _ seed) move

def edge (n : Nat) (b : Bool) : Job :=
  if b then ⟨n, n⟩ else ⟨n + 1, n⟩

theorem edge_right (n : Nat) (b : Bool) : correct (edge n b) b := by
  cases b <;> simp [correct, edge]

/-- Boundary judgments cannot be obtained by a strict comparison from
    any other correct judgment. -/
theorem boundary {q : Job} {b : Bool} {n : Nat} (ok : correct q b)
    (move : comparison q (edge n b) b) : q = edge n b := by
  cases q
  cases b <;> simp [edge, correct, comparison] at * <;> omega

theorem boundary_test {B : Basis} (basic : honest B) (linked : Bool)
    (m : Mode) (n : Nat) (b : Bool) :
    Reach linked B m (edge n b) b ↔
      ∃ s, B s (edge n b) b ∧ (s = m ∨ linked = true) := by
  rw [normal_form]
  constructor
  · rintro ⟨s, q, seed, move, link⟩
    have same := boundary (basic _ _ _ seed) move
    exact ⟨s, same ▸ seed, link⟩
  · rintro ⟨s, seed, link⟩
    exact ⟨s, _, seed, by cases b <;> simp [comparison], link⟩

def complete (linked : Bool) (B : Basis) (m : Mode) : Prop :=
  ∀ q b, correct q b → Reach linked B m q b

theorem covers {B : Basis} (basic : honest B) (linked : Bool) (m : Mode) :
    complete linked B m ↔
      ∀ n b, ∃ s, B s (edge n b) b ∧ (s = m ∨ linked = true) := by
  constructor
  · intro all n b
    exact (boundary_test basic linked m n b).mp (all _ _ (edge_right n b))
  · intro edges q b ok
    have step : comparison (edge q.limit b) q b := by
      cases b <;> simp [correct, edge, comparison] at * <;> omega
    exact .extend ((boundary_test basic linked m _ _).mpr (edges _ b)) step

/-- Asymmetric dependence in a setting with complete performance.
    Removing both directions of transfer leaves one side complete. -/
def priority (B : Basis) (m : Mode) : Prop :=
  (∀ k, complete true B k) ∧ complete false B m ∧ ¬ complete false B (opposite m)

theorem alone {B : Basis} (basic : honest B) (m : Mode) :
    complete false B m ↔ ∀ n b, B m (edge n b) b := by
  simp [covers basic]

theorem priority_test {B : Basis} (basic : honest B) (m : Mode) :
    priority B m ↔
      (∀ n b, B m (edge n b) b) ∧ (∃ n b, ¬ B (opposite m) (edge n b) b) := by
  constructor
  · rintro ⟨_, yes, no⟩
    refine ⟨(alone basic _).mp yes, ?_⟩
    apply Classical.byContradiction
    intro all
    exact no ((alone basic _).mpr fun n b => Classical.byContradiction
      fun miss => all ⟨n, b, miss⟩)
  · rintro ⟨yes, n, b, no⟩
    exact ⟨fun k => (covers basic true k).mpr fun r y => ⟨m, yes r y, .inr rfl⟩,
      (alone basic _).mpr yes, fun ready => no ((alone basic _).mp ready n b)⟩

/- Assign each minimally informative case to a primitive source. -/
def lesson (source : Bool → Mode) : Basis :=
  fun m q b => m = source b ∧ ∃ n, q = edge n b

def workshop := lesson (fun _ => handle)
def manual := lesson (fun _ => assertFit)
def mixed := lesson (fun b => if b then handle else assertFit)

theorem lesson_right (s : Bool → Mode) : honest (lesson s) := by
  rintro m q b ⟨_, n, rfl⟩
  exact edge_right n b

theorem full_agreement (source : Bool → Mode) (m : Mode) (q : Job) (b : Bool) :
    Reach true (lesson source) m q b ↔ rich q = b := by
  rw [← rich_exact]
  refine ⟨sound (lesson_right source), ?_⟩
  have all := (covers (lesson_right source) true m).mpr
    (fun n y => ⟨source y, ⟨rfl, n, rfl⟩, .inr rfl⟩)
  exact all q b

theorem reversal :
    priority workshop handle ∧ priority manual assertFit ∧ ¬ priority manual handle ∧
    (∀ m q b, Reach true workshop m q b ↔ Reach true manual m q b) := by
  constructor
  · exact (priority_test (lesson_right _) _).mpr
      ⟨fun n _ => ⟨rfl, n, rfl⟩, 0, true, fun h => by cases h.1⟩
  constructor
  · exact (priority_test (lesson_right _) _).mpr
      ⟨fun n _ => ⟨rfl, n, rfl⟩, 0, false, fun h => by cases h.1⟩
  constructor
  · intro h
    have bad := ((priority_test (lesson_right _) _).mp h).1 0 true
    cases bad.1
  · exact fun m q b => (full_agreement _ m q b).trans (full_agreement _ m q b).symm

theorem no_extensional_test :
    ¬ ∃ decideFrom : Basis → Prop,
      ∀ B, honest B → (decideFrom (Reach true B) ↔ priority B handle) := by
  rintro ⟨test, adequate⟩
  have eq : Reach true workshop = Reach true manual :=
    funext fun m => funext fun q => funext fun b => propext (reversal.2.2.2 m q b)
  have hit := (adequate workshop (lesson_right _)).mpr reversal.1
  exact reversal.2.2.1 ((adequate manual (lesson_right _)).mp (eq ▸ hit))

theorem silent_trial :
    Reach false workshop handle trim false ∧
    ¬ (∃ q b, Reach false workshop assertFit q b) ∧
    ¬ Reach false manual handle trim false := by
  refine ⟨.start ⟨rfl, 2, rfl⟩, ?_, ?_⟩
  · rintro ⟨q, b, h⟩
    obtain ⟨m, p, seed, _, rfl | bad⟩ := normal_form.mp h
    · cases seed.1
    · cases bad
  · intro h
    obtain ⟨m, p, seed, _, rfl | bad⟩ := normal_form.mp h
    · cases seed.1
    · cases bad

theorem mixed_control :
    (∀ m q b, Reach true mixed m q b ↔ rich q = b) ∧ (∀ m, ¬ priority mixed m) := by
  refine ⟨full_agreement _, ?_⟩
  intro m h
  have all := ((priority_test (lesson_right _) _).mp h).1
  cases m
  · cases (all 0 false).1
  · cases (all 0 true).1

theorem novel_task {B : Basis} (basic : honest B) (n : Nat)
    (limited : ∀ m q b, B m q b → q.limit ≤ n) (m : Mode) (b : Bool) :
    ¬ Reach true B m (edge (n+1) b) b := by
  intro h
  obtain ⟨s, seed, _⟩ := (boundary_test basic _ _ _ _).mp h
  have small := limited s _ _ seed
  cases b <;> simp [edge] at small <;> omega

def practiceTo (n : Nat) : Basis := fun m q b => workshop m q b ∧ q.limit ≤ n

theorem training_and_transfer (n : Nat) :
    (∀ m q b, q.limit ≤ n → (Reach true (practiceTo n) m q b ↔ Reach true manual m q b)) ∧
    (∀ m b, Reach true manual m (edge (n+1) b) b ∧
      ¬ Reach true (practiceTo n) m (edge (n+1) b) b) := by
  have basic : honest (practiceTo n) :=
    fun m q b seed => lesson_right (fun _ => handle) m q b seed.1
  constructor
  · intro m q b small
    rw [manual, full_agreement, ← rich_exact]
    refine ⟨sound basic, ?_⟩
    intro ok
    have within : (edge q.limit b).limit ≤ n := by cases b <;> exact small
    exact normal_form.mpr ⟨handle, edge q.limit b, ⟨⟨rfl, q.limit, rfl⟩, within⟩,
      by cases b <;> simp [comparison, correct, edge] at * <;> omega, .inr rfl⟩
  · intro m b
    exact ⟨(full_agreement _ m _ b).mpr ((rich_exact _ _).mp (edge_right _ b)),
      novel_task basic n (fun _ _ _ h => h.2) m b⟩

/-- Test interpretive priority on the jobs this agent actually handles.
A seed in the other mode is supported at the same job without borrowing
from it. No completeness or agreement about every possible job is required. -/
def grounds (B : Basis) (m : Mode) : Prop :=
  ∀ q b, B (opposite m) q b → Reach false B m q b

/-- Local support of the other mode's primitive judgments is necessary
and sufficient for eliminating all transfers to get any connected result. -/
theorem elimination (B : Basis) (m : Mode) :
    grounds B m ↔ ∀ k q b, Reach true B k q b → Reach false B m q b := by
  constructor
  · intro h k q b ready
    obtain ⟨s, p, seed, cmp, _⟩ := normal_form.mp ready
    apply Reach.extend _ cmp
    by_cases eq : s = m
    · subst s
      exact .start seed
    · have swap : s = opposite m := by cases s <;> cases m <;> simp_all [opposite]
      subst s
      exact h p b seed
  · exact fun h q b seed => h _ q b (.start seed)

theorem with_coverage {B : Basis} (ok : honest B) (m : Mode) :
    priority B m ↔ (∀ k, complete true B k) ∧ grounds B m ∧ ¬ grounds B (opposite m) := by
  have both (all : ∀ k, complete true B k) (s : Mode) :
      grounds B s ↔ complete false B s :=
    ⟨fun h q b hit => (elimination B s).mp h s q b (all s q b hit),
      fun h q b seed => h _ _ (ok _ _ _ seed)⟩
  constructor
  · rintro ⟨all, yes, no⟩
    exact ⟨all, (both all _).mpr yes, fun h => no ((both all _).mp h)⟩
  · rintro ⟨all, yes, no⟩
    exact ⟨all, (both all _).mp yes, fun h => no ((both all _).mpr h)⟩

/-- A finite apprenticeship supports every available assertion from
handling, but neither mode can answer every future task. -/
theorem limited_priority (n : Nat) :
    grounds (practiceTo n) handle ∧ ¬ grounds (practiceTo n) assertFit ∧
    ¬ priority (practiceTo n) handle := by
  refine ⟨?_, ?_, ?_⟩
  · intro q b seed
    cases seed.1.1
  · intro h
    have origin : practiceTo n handle (edge 0 true) true :=
      ⟨⟨rfl, 0, rfl⟩, Nat.zero_le _⟩
    have linked : Reach true (practiceTo n) handle (edge 0 true) true := .start origin
    obtain ⟨s, _, seed, _, rfl | bad⟩ :=
      normal_form.mp ((elimination _ _).mp h _ _ _ linked)
    · cases seed.1.1
    · cases bad
  · intro h
    exact ((training_and_transfer n).2 handle true).2
      (h.1 handle _ _ (edge_right (n + 1) true))

/- A more exact test for treating the tool as having a context-independent
   weight. Keep all other dimensions fixed and vary the jobs available. -/
namespace Measurement

def same (available : Nat → Prop) (w v : Nat) : Prop :=
  ∀ k, available k → (correct ⟨w,k⟩ true ↔ correct ⟨v,k⟩ true)

theorem separating (available : Nat → Prop) (w v : Nat) (le : w ≤ v) :
    same available w v ↔ ¬ ∃ k, available k ∧ w ≤ k ∧ k < v := by
  simp only [same, correct, ↓reduceIte]
  constructor
  · rintro eq ⟨k, a, l, u⟩
    exact Nat.not_le.mpr u ((eq k a).mp l)
  · intro h k a
    exact ⟨fun l => Nat.le_of_not_lt (fun u => h ⟨k, a, l, u⟩), Nat.le_trans le⟩

/-- Identifying a single integer weight need not require identifying all.
Its two adjacent discriminations are both necessary, except at zero. -/
theorem calibrate (available : Nat → Prop) (w : Nat) :
    (∀ v, same available w v → v = w) ↔
    available w ∧ (∀ k, w = k + 1 → available k) := by
  constructor
  · intro exactWeight
    constructor
    · apply Classical.byContradiction
      intro missing
      have m := (separating available w (w+1) (by omega)).mpr
        (by rintro ⟨k, a, l, u⟩; exact missing (by exact (show k = w by omega) ▸ a))
      have h := exactWeight _ m
      omega
    · rintro k rfl
      apply Classical.byContradiction
      intro missing
      have m := (separating available k (k+1) (by omega)).mpr
        (by rintro ⟨j, a, l, u⟩; exact missing (by exact (show j = k by omega) ▸ a))
      have h := exactWeight k (fun i a => (m i a).symm)
      omega
  · rintro ⟨upper, lower⟩ v h
    have high : v ≤ w := (h w upper).mp (by simp [correct])
    cases w with
    | zero => omega
    | succ k =>
      have low : ¬ v ≤ k := fun l => by
        have impossible : k+1 ≤ k := (h k (lower k rfl)).mpr l
        omega
      omega

/-- If both scale and objects are unknown, even a complete cross-table
of suitability is invariant under a common positive shift. -/
theorem shifted {Tool Task : Type} (w : Tool → Nat) (limit : Task → Nat) (c : Nat)
    (t : Tool) (j : Task) (b : Bool) :
    (correct ⟨w t,limit j⟩ b ↔ correct ⟨w t+c+1,limit j+c+1⟩ b) ∧ w t ≠ w t+c+1 := by
  cases b <;> simp [correct] <;> omega

end Measurement

/- Capabilities are not utterances. Fix an observable nonverbal act of
   correction in a practice. A population lists which repertoires can
   underlie that act, not just which skills were exercised on this occasion. -/
namespace Repair
variable {Skill : Type}
abbrev Repertoires (S : Type) := (S → Prop) → Prop

def always (P : Repertoires Skill) (a : Skill) : Prop :=
  ∀ s, P s → s a

def needsSome (P : Repertoires Skill) (says : Skill → Prop) : Prop :=
  ∀ s, P s → ∃ a, says a ∧ s a

def oneRequired (P : Repertoires Skill) (says : Skill → Prop) : Prop :=
  ∃ a, says a ∧ always P a

/-- A test of prerequisites may ask whether any conjunction of skills
suffices for one further skill throughout the observed class. -/
def rule (P : Repertoires Skill) (conditions : Skill → Prop) (result : Skill) : Prop :=
  ∀ s, P s → (∀ a, conditions a → s a) → s result

def enlarged (P : Repertoires Skill) : Repertoires Skill :=
  fun s => P s ∨ s = always P

theorem preserves_rules (P : Repertoires Skill) (conditions : Skill → Prop) (b : Skill) :
    rule (enlarged P) conditions b ↔ rule P conditions b := by
  constructor
  · exact fun h s p => h s (.inl p)
  · rintro h s (p | rfl) skills
    · exact h s p skills
    · exact fun r p => h r p (fun a ha => skills a ha r p)

/-- What the entire stock of such tests settles about assertoric capacity.
We range over all nonempty classes with the same conditional rules. -/
theorem necessity_test (P : Repertoires Skill) (says : Skill → Prop) :
    (∀ Q : Repertoires Skill, (∃ s, Q s) →
      (∀ c a, rule Q c a ↔ rule P c a) → needsSome Q says) ↔ oneRequired P says := by
  constructor
  · intro forces
    exact forces (enlarged P) ⟨always P, .inr rfl⟩ (preserves_rules P)
      (always P) (.inr rfl)
  · rintro ⟨a, spoken, mandatory⟩ Q _ eq s possible
    have none : rule P (fun _ => False) a := fun r hr _ => mandatory r hr
    exact ⟨a, spoken, (eq _ a).mpr none s possible (fun _ h => False.elim h)⟩

/-- The quantifier exchange is valid for all proposed classes of skills
exactly when the common repertoire is itself possible. -/
theorem closure_price (P : Repertoires Skill) :
    (∀ says, needsSome P says → oneRequired P says) ↔ P (always P) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro absent
    have unavoidable : needsSome P (fun a => ¬ always P a) := by
      intro s p
      apply Classical.byContradiction
      intro no
      have eq : s = always P := by
        funext a
        apply propext
        exact ⟨fun here => Classical.byContradiction (fun ha => no ⟨a, ha, here⟩),
          fun must => must s p⟩
      exact absent (eq ▸ p)
    obtain ⟨_, n, y⟩ := h _ unavoidable
    exact n y
  · exact fun possible _ necessary => necessary (always P) possible

inductive Ability where
  | replaceTool | report (language : Bool)
  deriving DecidableEq
open Ability

def verbal : Ability → Prop
  | replaceTool => False
  | report _ => True

def trained (lang : Bool) : Ability → Prop
  | replaceTool => True
  | report k => k = lang

def speakers : Repertoires Ability := fun s => ∃ lang, s = trained lang

theorem rival_populations :
    always speakers replaceTool ∧ always (enlarged speakers) replaceTool ∧
    needsSome speakers verbal ∧ ¬ needsSome (enlarged speakers) verbal ∧
    (∀ c a, rule speakers c a ↔ rule (enlarged speakers) c a) := by
  have act : always speakers replaceTool := by rintro _ ⟨l, rfl⟩; exact True.intro
  refine ⟨act, ?_, ?_, ?_, fun c a => (preserves_rules speakers c a).symm⟩
  · rintro s (h | rfl)
    · exact act s h
    · exact act
  · rintro _ ⟨l, rfl⟩
    exact ⟨report l, True.intro, rfl⟩
  · intro need
    obtain ⟨a, spoken, common⟩ := need (always speakers) (.inr rfl)
    cases a with
    | replaceTool => exact spoken
    | report l =>
      have impossible : l = !l := common (trained (!l)) ⟨!l, rfl⟩
      cases l <;> cases impossible

end Repair

end Reconstruction

end Philosophy.Arguments.Assertion
end
