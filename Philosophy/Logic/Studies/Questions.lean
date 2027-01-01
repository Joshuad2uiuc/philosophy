module

public import Init

/-!
# Resolving a question and introducing a referent

In the first fragment a state lists possible situations. A question
specifies which states settle it. In the second, the input and output
are assignments of referents to variables. A discourse can change an
assignment even when its sole contribution to truth is an existence test.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Questions

/-- Downward closure and coverage follow the basic inquisitive account
surveyed by Cross and Roelofsen, *Questions* §2.3.1. -/
structure Issue (W : Type) where
  settles : (W → Prop) → Prop
  stronger : ∀ s t, (∀ w, t w → s w) → settles s → settles t
  point : ∀ w, settles (fun v => v = w)

namespace Issue

variable {W A B : Type}

/-- An exhaustive answer assigns one label to each situation.
Agreement on the label induces the partition. -/
def partition (q : W → A) : Issue W where
  settles s := ∀ x y, s x → s y → q x = q y
  stronger _ _ sub h x y hx hy := h x y (sub x hx) (sub y hy)
  point _ _ _ hx hy := congrArg q (hx.trans hy.symm)

/-- Every resolution of the first question also resolves the second. -/
def entails (q r : Issue W) := ∀ s, q.settles s → r.settles s

theorem refinement (q : W → A) (r : W → B) :
    entails (partition q) (partition r) ↔ ∀ x y, q x = q y → r x = r y := by
  constructor
  · intro h x y e
    have cell : (partition q).settles (fun w => q x = q w) :=
      fun _ _ ha hb => ha.symm.trans hb
    exact h _ cell x y rfl e
  · exact fun refine _ h x y hx hy => refine x y (h x y hx hy)

/-- Red and blue lines run independently. The full timetable settles
whether red runs. A red service can coexist with either blue answer. -/
theorem timetable :
    entails (partition (fun w : Bool × Bool => w)) (partition Prod.fst) ∧
    ¬entails (partition Prod.fst) (partition (fun w : Bool × Bool => w)) := by
  rw [refinement, refinement]
  refine ⟨fun _ _ e => congrArg Prod.fst e, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd (h (true, false) (true, true) rfl))

/-- One reading of a conditional question. Ignore situations in which
the condition fails when deciding if the issue has been dispelled. -/
def given (p : W → Prop) (q : Issue W) : Issue W where
  settles s := q.settles (fun w => s w ∧ p w)
  stronger _ _ sub h := q.stronger _ _ (fun w hw => ⟨sub w hw.1, hw.2⟩) h
  point w := q.stronger _ _ (fun _ hw => hw.1) (q.point w)

/-- Every partition survives this test. If two states share a situation,
each of them must have the same answer throughout as at that situation. -/
theorem join_overlapping (q : W → A) {s t : W → Prop}
    (hs : (partition q).settles s) (ht : (partition q).settles t)
    (common : ∃ w, s w ∧ t w) :
    (partition q).settles (fun w => s w ∨ t w) := by
  obtain ⟨z, sz, tz⟩ := common
  have label : ∀ x, s x ∨ t x → q x = q z :=
    fun x hx => hx.elim (fun h => hs x z h sz) (fun h => ht x z h tz)
  exact fun x y hx hy => (label x hx).trans (label y hy).symm

inductive Journey where
  | cancelled | stops | passes
  deriving DecidableEq

open Journey

def runs (j : Journey) := j ≠ cancelled
def stop_answer (j : Journey) := decide (j = stops)
def if_running := given runs (partition stop_answer)

/-- Both answers leave cancellation open. Together they leave the
disagreement between stopping and passing open too. -/
theorem overlapping_answers :
    let yes := fun j : Journey => j ≠ passes
    let no := fun j : Journey => j ≠ stops
    if_running.settles yes ∧ if_running.settles no ∧
    (∃ j, yes j ∧ no j) ∧ ¬if_running.settles (fun j => yes j ∨ no j) := by
  refine ⟨?_, ?_, ⟨cancelled, by decide, by decide⟩, ?_⟩
  · intro x y hx hy
    cases x <;> cases y <;> simp_all [runs, stop_answer]
  · intro x y hx hy
    cases x <;> cases y <;> simp_all [runs, stop_answer]
  · intro h
    have e := h stops passes ⟨.inl (by decide), by simp [runs]⟩ ⟨.inr (by decide), by simp [runs]⟩
    exact Bool.false_ne_true e.symm

/-- No relabelling, even with an arbitrary supply of answer labels,
can turn this resolution policy into a partition. -/
theorem no_partition (q : Journey → A) :
    ¬∀ s, if_running.settles s ↔ (partition q).settles s := by
  intro h
  obtain ⟨yes, no, meet, fail⟩ := overlapping_answers
  exact fail ((h _).mpr (join_overlapping q ((h _).mp yes) ((h _).mp no) meet))

/-- Once all live situations meet the condition, the ordinary question
and the conditional have the very same resolutions. -/
theorem condition_known {s p : W → Prop} (q : Issue W) (known : ∀ w, s w → p w) :
    (given p q).settles s ↔ q.settles s :=
  ⟨fun h => q.stronger _ _ (fun w hw => ⟨hw, known w hw⟩) h,
    fun h => q.stronger _ _ (fun _ hw => hw.1) h⟩

theorem running_train (s : Journey → Prop) (service : ∀ w, s w → runs w) :
    if_running.settles s ↔ (partition stop_answer).settles s :=
  condition_known _ service

end Issue

namespace Discourse

/-!
A fragment of Groenendijk and Stokhof's dynamic predicate logic.
An update relates total assignments. Atomic tests keep the current
assignment. A reset can change at most the designated variable.
-/

abbrev Update (V D : Type) := (V → D) → (V → D) → Prop

variable {V D : Type}

def check (p : (V → D) → Prop) : Update V D := fun g h => g = h ∧ p g
def reset (x : V) : Update V D := fun g h => ∀ y, y ≠ x → g y = h y
def seq (a b : Update V D) : Update V D := fun g h => ∃ k, a g k ∧ b k h
def succeeds (a : Update V D) (g : V → D) := ∃ h, a g h
def neg (a : Update V D) := check (fun g => ¬succeeds a g)
def introduces (x : V) (p : D → Prop) := seq (reset x) (check (fun g => p (g x)))

/-- The consequent must succeed at every output of the antecedent.
The conditional itself leaves the input assignment unchanged. -/
def conditional (a b : Update V D) := check (fun g => ∀ h, a g h → succeeds b h)

theorem check_iff (p : (V → D) → Prop) (g : V → D) :
    succeeds (check p) g ↔ p g :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨g, rfl, h⟩⟩

theorem intro_iff (x : V) (p : D → Prop) (g h : V → D) :
    introduces x p g h ↔ reset x g h ∧ p (h x) := by
  constructor
  · rintro ⟨k, r, e, hk⟩
    cases e
    exact ⟨r, hk⟩
  · exact fun ⟨r, hp⟩ => ⟨h, r, rfl, hp⟩

/-- The indefinite can bind a variable outside its own clause. -/
theorem carry (x : V) (p q : D → Prop) (g h : V → D) :
    seq (introduces x p) (check (fun k => q (k x))) g h ↔
      reset x g h ∧ p (h x) ∧ q (h x) := by
  constructor
  · rintro ⟨k, h₁, e, h₂⟩
    cases e
    exact ⟨((intro_iff ..).mp h₁).1, ((intro_iff ..).mp h₁).2, h₂⟩
  · exact fun ⟨r, hp, hq⟩ => ⟨h, (intro_iff ..).mpr ⟨r, hp⟩, rfl, hq⟩

inductive Folder where
  | blue | red
  deriving DecidableEq

open Folder

def initial : Unit → Folder := fun _ => blue
def select_red := introduces () (· = red)
def is_red : Update Unit Folder := check (fun g => g () = red)

/-- The only variable initially picks out the blue folder. -/
theorem order_matters :
    succeeds (seq select_red is_red) initial ∧
    ¬succeeds (seq is_red select_red) initial := by
  refine ⟨⟨fun _ => red, (carry () (· = red) (· = red) initial (fun _ => red)).mpr ⟨?_, rfl, rfl⟩⟩, ?_⟩
  · intro y ne
    exact (ne (Subsingleton.elim _ _)).elim
  · rintro ⟨_, _, ⟨_, e⟩, _⟩
    cases e

/-- Double negation can preserve success while losing access to
the witness. No general double negation elimination is needed. -/
theorem witness_lost :
    succeeds (neg (neg select_red)) initial ∧
    ¬succeeds (seq (neg (neg select_red)) is_red) initial := by
  obtain ⟨_, k, found, _⟩ := order_matters.1
  refine ⟨(check_iff ..).mpr ?_, ?_⟩
  · rintro ⟨_, _, no⟩
    exact no ⟨k, found⟩
  · rintro ⟨_, _, ⟨e, _⟩, _, eq⟩
    cases e
    cases eq

/-- Two variables, indexed by false for a reader and true for a book.
The sets of readers and books are implicit in the borrowing relation. -/
def loans (borrow : D → D → Prop) : Update Bool D :=
  seq (seq (reset false) (reset true))
    (check (fun g => borrow (g false) (g true)))

theorem loans_iff (borrow : D → D → Prop) (g h : Bool → D) :
    loans borrow g h ↔ borrow (h false) (h true) := by
  constructor
  · rintro ⟨_, _, e, hb⟩
    cases e
    exact hb
  · intro hb
    refine ⟨h, ⟨fun b => if b then g true else h false, ?_, ?_⟩, rfl, hb⟩
    · intro b ne
      cases b <;> simp_all
    · intro b ne
      cases b <;> simp_all

def receipts (issued : D → D → Prop) : Update Bool D :=
  check (fun h => issued (h false) (h true))

/-- A strong reading of a conditional with two linked pronouns. -/
theorem every_loan (borrow issued : D → D → Prop) (g : Bool → D) :
    succeeds (conditional (loans borrow) (receipts issued)) g ↔
      ∀ reader book, borrow reader book → issued reader book := by
  constructor
  · rintro ⟨_, _, good⟩ r b loan
    let h := fun i : Bool => if i then b else r
    have ok := good h ((loans_iff ..).mpr loan)
    exact (check_iff _ h).mp ok
  · intro all
    refine (check_iff ..).mpr ?_
    intro h loan
    exact (check_iff ..).mpr (all _ _ ((loans_iff ..).mp loan))

/-- One patron borrows both books but gets a receipt for only one. -/
theorem missed_receipt (g : Bool → Nat) :
    let borrow := fun r b : Nat => r = 0 ∧ (b = 1 ∨ b = 2)
    let issued := fun r b : Nat => r = 0 ∧ b = 1
    (∀ r, (∃ b, borrow r b) → ∃ b, borrow r b ∧ issued r b) ∧
    ¬succeeds (conditional (loans borrow) (receipts issued)) g := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨_, hr, _⟩
    exact ⟨1, ⟨hr, .inl rfl⟩, hr, rfl⟩
  · intro h
    have miss := (every_loan ..).mp h 0 2 ⟨rfl, .inr rfl⟩
    exact (by decide : (2 : Nat) ≠ 1) miss.2

end Discourse
end Philosophy.Logic.Studies.Questions
