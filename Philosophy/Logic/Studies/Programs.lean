module

public import Init

/-!
# Actions, finite executions and infinite repetition

We interpret propositions as predicates and programs as relations. This is a
semantic fragment, with no syntax or completeness claim. The vase model adapts
the example in *The Logic of Action* §4.1. We make the listed preconditions
necessary as well as sufficient and let a drop end the holding of its object.

The program operations follow *Propositional Dynamic Logic* §§2.1 and 3.2.
Following §3.3, a separate predicate witnesses infinite repetition of the
guarded body. The queue comparison is our example.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Programs

variable {S : Type}

abbrev Program (S : Type) := S → S → Prop

def box (r : Program S) (p : S → Prop) (s : S) : Prop :=
  ∀ t, r s t → p t

def diamond (r : Program S) (p : S → Prop) (s : S) : Prop :=
  ∃ t, r s t ∧ p t

def seq (r q : Program S) : Program S := fun s t => ∃ u, r s u ∧ q u t

def choice (r q : Program S) : Program S := fun s t => r s t ∨ q s t

def test (p : S → Prop) : Program S := fun s t => p s ∧ t = s

/-- Zero or finitely many repetitions, recorded in execution order. -/
inductive Star (r : Program S) : Program S where
  | stop (s : S) : Star r s s
  | step {s u t : S} : r s u → Star r u t → Star r s t

theorem star_invariant {r : Program S} {p : S → Prop}
    (preserve : ∀ s, p s → box r p s) (s : S) (initial : p s) :
    box (Star r) p s := by
  intro t run
  induction run with
  | stop => exact initial
  | step edge _ ih => exact ih (preserve _ initial _ edge)

theorem diamond_seq (r q : Program S) (p : S → Prop) (s : S) :
    diamond (seq r q) p s ↔ diamond r (diamond q p) s := by
  constructor
  · rintro ⟨t, ⟨u, h, k⟩, goal⟩
    exact ⟨u, h, t, k, goal⟩
  · rintro ⟨u, h, t, k, goal⟩
    exact ⟨t, ⟨u, h, k⟩, goal⟩

namespace Vase

/-- Each object has two changeable properties. Fragility is fixed separately. -/
structure State (I : Type) where
  held : I → Prop
  broken : I → Prop

inductive Move (I : Type) where
  | drop (item : I)
  | repair (item : I)

open Move
variable {I : Type}

def legal (s : State I) : Move I → Prop
  | drop i => s.held i
  | repair i => s.broken i

/-- A positive effect breaks a fragile vase. Otherwise prior damage persists
unless the action repairs this particular vase. -/
def update (fragile : I → Prop) (a : Move I) (s : State I) : State I where
  held j := s.held j ∧ a ≠ drop j
  broken j := (a = drop j ∧ fragile j) ∨ (s.broken j ∧ a ≠ repair j)

def perform (fragile : I → Prop) (a : Move I) : Program (State I) :=
  fun s t => legal s a ∧ t = update fragile a s

theorem diamond_perform (f : I → Prop) (a : Move I) (p : State I → Prop) (s : State I) :
    diamond (perform f a) p s ↔ legal s a ∧ p (update f a s) := by
  constructor
  · rintro ⟨t, ⟨ok, rfl⟩, hp⟩
    exact ⟨ok, hp⟩
  · exact fun h => ⟨_, ⟨h.1, rfl⟩, h.2⟩

/-- Regress a two-action goal to exact conditions on the initial state.
A sturdy vase can also be repaired after a drop if it was already damaged. -/
theorem drop_repair_iff (fragile : I → Prop) (s : State I) (i : I) :
    diamond (seq (perform fragile (drop i)) (perform fragile (repair i)))
        (fun t => ¬ t.broken i) s ↔
      s.held i ∧ (fragile i ∨ s.broken i) := by
  simp [diamond_seq, diamond_perform, legal, update]

/-- A plan can contain any number of drops and repairs of other items. -/
theorem untouched (fragile : I → Prop) (j : I) (s : State I) :
    box (Star (fun u v => ∃ a, a ≠ drop j ∧ a ≠ repair j ∧ perform fragile a u v))
      (fun t => t.broken j ↔ s.broken j) s := by
  refine star_invariant (p := fun t : State I => t.broken j ↔ s.broken j) ?_ s Iff.rfl
  rintro u hu v ⟨a, hd, hr, _, rfl⟩
  simpa [update, hd, hr] using hu

/-- Keep every positive consequence and the effect of repair. Remove only
the requirement that every new break have an accounted-for cause. -/
def incomplete (fragile : I → Prop) (a : Move I) : Program (State I) :=
  fun s t => legal s a ∧ t.held = (update fragile a s).held ∧
    (∀ j, (update fragile a s).broken j → t.broken j) ∧
    (∀ j, a = repair j → ¬ t.broken j)

theorem weakening {fragile : I → Prop} {a : Move I} {s t : State I}
    (h : perform fragile a s t) : incomplete fragile a s t := by
  obtain ⟨ok, rfl⟩ := h
  refine ⟨ok, rfl, fun _ => id, ?_⟩
  rintro j rfl
  simp [update]

/-- Both vases are intact. Dropping the first can now also break the second.
The original result remains available under the weakened specification. -/
theorem extra_break :
    let s : State Bool := ⟨fun i => i = false, fun _ => False⟩
    let f : Bool → Prop := fun _ => True
    let a : Move Bool := drop false
    box (perform f a) (fun t => ¬ t.broken true) s ∧
    diamond (incomplete f a) (fun t => ¬ t.broken true) s ∧
    diamond (incomplete f a) (fun t => t.broken true) s := by
  intro s f a
  refine ⟨?_, ⟨update f a s, weakening ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro t ⟨_, rfl⟩
    simp [update, s, a]
  · simp [update, s, a]
  · exact ⟨⟨(update f a s).held, fun _ => True⟩,
      ⟨rfl, rfl, fun _ _ => trivial, fun _ eq => nomatch eq⟩, trivial⟩

end Vase

/-- A while loop is a finite repetition of a guarded body followed by an exit test. -/
def loop (g : S → Prop) (body : Program S) : Program S :=
  seq (Star (seq (test g) body)) (test (fun s => ¬ g s))

theorem loop_rule {g inv : S → Prop} {body : Program S}
    (preserve : ∀ s, g s → inv s → box body inv s) (s : S) (start : inv s) :
    box (loop g body) (fun t => inv t ∧ ¬ g t) s := by
  rintro t ⟨u, path, done, rfl⟩
  refine ⟨star_invariant ?_ s start t path, done⟩
  rintro x hx y ⟨z, ⟨gx, rfl⟩, step⟩
  exact preserve z gx hx y step

/-- An extra observation beyond the finite input-output relation. -/
def repeats (r : Program S) (s : S) : Prop :=
  ∃ path : Nat → S, path 0 = s ∧ ∀ n, r (path n) (path (n+1))

namespace Letter

inductive Status where
  | blank
  | stamped
  | sent

open Status

def stamp : Program Status := fun s t => s = blank ∧ t = stamped
def post : Program Status := fun s t => s = stamped ∧ t = sent

/-- Choosing once between two repetitions keeps a blank letter in the office.
Choosing anew at each round permits stamping and then posting it. -/
theorem mixed_rounds :
    box (choice (Star stamp) (Star post)) (fun s => s ≠ sent) blank ∧
    diamond (Star (choice stamp post)) (fun s => s = sent) blank := by
  constructor
  · rintro s (stamps | posts)
    · have keep : ∀ x, x ≠ sent → box stamp (fun y => y ≠ sent) x := by
        rintro x _ y ⟨_, rfl⟩
        exact fun h => nomatch h
      exact star_invariant keep blank (fun h => nomatch h) s stamps
    · have keep : ∀ x, x = blank → box post (fun y => y = blank) x := by
        rintro x rfl y ⟨bad, _⟩
        cases bad
      have eq := star_invariant keep blank rfl s posts
      exact fun h => nomatch eq.symm.trans h
  · exact ⟨sent, .step (u := stamped) (Or.inl ⟨rfl, rfl⟩)
      (.step (Or.inr ⟨rfl, rfl⟩) (.stop sent)), rfl⟩

end Letter

namespace Queue

structure State where
  waiting : Nat
  sent : Nat

def pending (s : State) : Prop := 0 < s.waiting

def send : Program State := fun s t =>
  s.waiting = t.waiting + 1 ∧ t.sent = s.sent + 1

/-- A service round sends one item or, if permitted, does nothing. -/
def round (idle : Bool) : Program State :=
  choice send (test (fun _ => idle = true))

def drain (idle : Bool) := loop pending (round idle)

/-- Exact finite behavior. The forward direction uses conservation of the
total item count. The reverse direction constructs a run with no idle rounds. -/
theorem drain_iff (idle : Bool) (s t : State) :
    drain idle s t ↔ t.waiting = 0 ∧ t.sent = s.waiting + s.sent := by
  constructor
  · intro run
    let inv := fun u : State => u.waiting + u.sent = s.waiting + s.sent
    have keep : ∀ u, pending u → inv u → box (round idle) inv u := by
      rintro u _ eq v (⟨h, k⟩ | ⟨_, rfl⟩)
      · unfold inv at *
        rw [h, Nat.succ_add] at eq
        rw [k, Nat.add_succ]
        exact eq
      · exact eq
    obtain ⟨count, done⟩ := loop_rule keep s rfl t run
    have empty := Nat.eq_zero_of_not_pos done
    exact ⟨empty, by simpa [inv, empty] using count⟩
  · obtain ⟨n, m⟩ := s
    induction n generalizing m with
    | zero =>
      intro h
      have eq : t = ⟨0, m⟩ := by
        cases t
        simp_all
      exact ⟨_, Star.stop _, by simp [pending], eq⟩
    | succ n ih =>
      intro h
      have smaller : drain idle ⟨n, m+1⟩ t :=
        ih (m+1) ⟨h.1, h.2.trans (Nat.succ_add n m)⟩
      obtain ⟨u, tail, exitTest⟩ := smaller
      exact ⟨u, .step ⟨_, ⟨Nat.zero_lt_succ n, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ tail, exitTest⟩

/-- For either policy there is a successful exit and all exits deliver every item. -/
theorem delivered (idle : Bool) (s : State) :
    let done := fun t : State => t.waiting = 0 ∧ t.sent = s.waiting + s.sent
    box (drain idle) done s ∧ diamond (drain idle) done s :=
  ⟨fun t => (drain_iff idle s t).mp,
    ⟨⟨0, s.waiting + s.sent⟩, (drain_iff idle s _).mpr ⟨rfl, rfl⟩, rfl, rfl⟩⟩

/-- Despite identical finite outcomes, only the idle policy can run forever
on a nonempty queue. There is no fairness assumption. -/
theorem stalls_iff (idle : Bool) (s : State) :
    repeats (seq (test pending) (round idle)) s ↔ pending s ∧ idle = true := by
  constructor
  · rintro ⟨path, rfl, runs⟩
    obtain ⟨_, first, _⟩ := runs 0
    refine ⟨first.1, ?_⟩
    cases idle with
    | true => rfl
    | false =>
      have bound (n : Nat) : (path n).waiting + n = (path 0).waiting := by
        induction n with
        | zero => rfl
        | succ n ih =>
          obtain ⟨u, ⟨_, rfl⟩, h⟩ := runs n
          rcases h with ⟨step, _⟩ | ⟨bad, _⟩
          · rw [step, Nat.succ_add] at ih
            exact ih
          · cases bad
      let n := (path 0).waiting
      have impossible := Nat.le_add_left (n + 1) (path (n+1)).waiting
      rw [bound] at impossible
      exact False.elim (Nat.not_succ_le_self n impossible)
  · rintro ⟨h, rfl⟩
    exact ⟨fun _ => s, rfl, fun _ => ⟨s, ⟨h, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩⟩

end Queue
end Philosophy.Logic.Studies.Programs
