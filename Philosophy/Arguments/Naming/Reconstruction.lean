module

public import Std
import Philosophy.Logic.Paths

/-!
# Kripke — Names and descriptions

Can the description of Alexander’s teacher track Aristotle even in situations where someone
else teaches Alexander?
-/

@[expose] public section
namespace Philosophy.Arguments.Naming

/-! Strict predication with contingent existence. A term contributes at
    most one individual per world. Identity across worlds uses a common
    background domain, with a separate existence relation. -/
namespace Reconstruction

variable {W D : Type}
abbrev Term (W D : Type) := W → D → Prop
abbrev Frame (W : Type) := W → W → Prop

def Single (t : Term W D) := ∀ w x y, t w x → t w y → x = y
def sole (role : Term W D) (w : W) (x : D) :=
  role w x ∧ ∀ y, role w y → y = x

def name (alive : Term W D) (a : D) : Term W D :=
  fun w x => alive w x ∧ x = a

def description (role : Term W D) : Term W D := sole role

/-- The role is evaluated at the fixed context c. Existence for
    predication is still tested at the current world. -/
def actualized (alive role : Term W D) (c : W) : Term W D :=
  fun w x => alive w x ∧ sole role c x

theorem description_single (role : Term W D) : Single (description role) :=
  fun _ x _ hx hy => hy.2 x hx.1

theorem actual_single (alive role : Term W D) (c : W) :
    Single (actualized alive role c) :=
  fun _ x _ hx hy => hy.2.2 x hx.2.1

inductive Context (D : Type) where
  | existsAt (d : D)
  | defined
  | same (d : D)
  | has (k : Nat)
  | deny (p : Context D)
  | both (p q : Context D)
  | box (p : Context D)

inductive Path (R : Frame W) (w : W) : W → Prop where
  | here : Path R w w
  | next {v z} : Path R w v → R v z → Path R w z

variable (R : Frame W) (alive : Term W D) (P : Nat → Term W D)

def holds (t : Term W D) (w : W) : Context D → Prop
  | .existsAt x => alive w x
  | .defined => ∃ x, t w x
  | .same x => t w x
  | .has k => ∃ x, t w x ∧ P k w x
  | .deny p => ¬ holds t w p
  | .both p q => holds t w p ∧ holds t w q
  | .box p => ∀ v, R w v → holds t v p

def Equivalent (w : W) (t u : Term W D) :=
  ∀ p, holds R alive P t w p ↔ holds R alive P u w p

theorem replacement {t u : Term W D} {w : W}
    (eq : ∀ v, Path R w v → ∀ x, t v x ↔ u v x) :
    Equivalent R alive P w t u := by
  intro p
  suffices all : ∀ v, Path R w v → (holds R alive P t v p ↔ holds R alive P u v p) from
    all _ .here
  induction p with
  | existsAt _ => exact fun _ _ => Iff.rfl
  | defined => exact fun _ h => exists_congr (eq _ h)
  | same x => exact fun _ h => eq _ h x
  | has k => exact fun _ h => exists_congr fun _ => and_congr (eq _ h _) Iff.rfl
  | deny p ih => exact fun _ h => not_congr (ih _ h)
  | both p q ip iq => exact fun _ h => and_congr (ip _ h) (iq _ h)
  | box p ih =>
    intro v hv
    exact ⟨fun h z r => (ih z (.next hv r)).mp (h z r),
      fun h z r => (ih z (.next hv r)).mpr (h z r)⟩

def implies (p q : Context D) : Context D := .deny (.both p (.deny q))

theorem implication (t : Term W D) (w : W) (p q : Context D) :
    holds R alive P t w (implies p q) ↔
      (holds R alive P t w p → holds R alive P t w q) :=
  ⟨fun h hp => Classical.byContradiction (fun nq => h ⟨hp, nq⟩),
   fun h x => x.2 (h x.1)⟩

/-- A comparison retaining the fixed name in one position. The second
    clause also tests worlds in which the bearer is absent. -/
def checkAt (a : D) : Context D :=
  .both (implies (.existsAt a) (.same a)) (implies .defined (.existsAt a))

theorem local_criterion {t : Term W D} (s : Single t) (v : W) (a : D) :
    holds R alive P t v (checkAt a) ↔ ∀ x, name alive a v x ↔ t v x := by
  rw [checkAt, holds, implication, implication]
  constructor
  · rintro ⟨pos, neg⟩ x
    constructor
    · rintro ⟨e, rfl⟩
      exact pos e
    · intro h
      have e : alive v a := neg ⟨x, h⟩
      have eq := s v x a h (pos e)
      exact ⟨eq.symm ▸ e, eq⟩
  · intro h
    refine ⟨fun e => (h a).mp ⟨e, rfl⟩, ?_⟩
    rintro ⟨x, h'⟩
    obtain ⟨e, rfl⟩ := (h x).mpr h'
    exact e

def iterate (p : Context D) : Nat → Context D
  | 0 => p
  | n+1 => .box (iterate p n)

theorem reach_test (t : Term W D) (p : Context D) (w : W) :
    (∀ n, holds R alive P t w (iterate p n)) ↔
    ∀ v, Path R w v → holds R alive P t v p := by
  constructor
  · intro all v path
    suffices each : ∀ n, holds R alive P t v (iterate p n) from each 0
    exact Logic.Paths.forward (p := fun u => ∀ n, holds R alive P t u (iterate p n))
      ((Logic.Paths.directed Path.rec).mp path) (fun _ _ r ih n => ih (n+1) _ r) all
  · intro all n
    suffices each : ∀ v, Path R w v → holds R alive P t v (iterate p n) from each _ .here
    induction n with
    | zero => exact all
    | succ _ ih => exact fun _ h z r => ih z (.next h r)

/-- The modal argument, with its expressive requirements exposed.
    Arbitrary branching is allowed. A failed match can always be detected
    by a finite nest of boxes over the same two identity/existence tests. -/
theorem modal_criterion {t : Term W D} (s : Single t) (w : W) (a : D) :
    Equivalent R alive P w (name alive a) t ↔
      ∀ v, Path R w v → ∀ x, name alive a v x ↔ t v x := by
  refine ⟨?_, replacement R alive P⟩
  intro agree
  have test : ∀ n, holds R alive P t w (iterate (checkAt a) n) := by
    intro n
    apply (agree _).mp
    apply (reach_test R alive P (name alive a) (checkAt a) w).mpr _ n
    intro v _
    rw [checkAt, holds, implication, implication]
    refine ⟨fun e => ⟨e, rfl⟩, ?_⟩
    rintro ⟨x, e, rfl⟩
    exact e
  exact fun v h => (local_criterion R alive P s v a).mp
    ((reach_test R alive P t (checkAt a) w).mp test v h)

theorem role_change {w v : W} {a b : D} {role : Term W D}
    (path : Path R w v) (newHolder : sole role v b) (changed : b ≠ a) :
    ¬ Equivalent R alive P w (name alive a) (description role) := by
  intro eq
  have h := (modal_criterion R alive P (description_single role) w a).mp eq v path b
  exact changed (h.mpr newHolder).2

theorem fixing {c : W} {a : D} {role : Term W D} (h : sole role c a) :
    actualized alive role c = name alive a := by
  funext v x
  apply propext
  constructor
  · exact fun hx => ⟨hx.1, h.2 x hx.2.1⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e, h⟩

theorem rigidified {c : W} {a : D} {role : Term W D} (h : sole role c a) (w : W) :
    Equivalent R alive P w (name alive a) (actualized alive role c) := by
  rw [fixing alive h]
  exact fun _ => Iff.rfl

/-- Varying what counts as actual is different from traveling along R.
    Treat the name's bearer as fixed by a naming practice in each context. -/
theorem across_contexts (bearer : W → D) (role : Term W D)
    (present : ∀ c, alive c (bearer c)) :
    (∀ c, Equivalent R alive P c (name alive (bearer c)) (actualized alive role c)) ↔
      ∀ c, sole role c (bearer c) := by
  constructor
  · intro all c
    have h : holds R alive P (name alive (bearer c)) c (.same (bearer c)) := ⟨present c, rfl⟩
    exact ((all c (.same (bearer c))).mp h).2
  · exact fun h c => rigidified R alive P (h c) c

/-- A test restricted to worlds where a exists can miss rivals who
    occupy the role only after a ceases to exist. -/
def guarded (a : D) : Context D := implies (.existsAt a) (.same a)

inductive Person where
  | aristotle | rival

open Person

def allWorlds : Frame Bool := fun _ _ => True
def present : Term Bool Person := fun _ _ => True
def holder (w : Bool) : Person := if w then aristotle else rival
def teacher : Term Bool Person := fun w x => x = holder w
def teaches : Nat → Term Bool Person := fun _ => teacher

theorem one_teacher (w : Bool) : sole teacher w (holder w) :=
  ⟨rfl, fun _ => id⟩

theorem aristotle_test :
    (∀ x, name present aristotle true x ↔ description teacher true x) ∧
    holds allWorlds present teaches (description teacher) true (.box (.has 0)) ∧
    ¬ holds allWorlds present teaches (name present aristotle) true (.box (.has 0)) ∧
    ¬ Equivalent allWorlds present teaches true (name present aristotle) (description teacher) ∧
    Equivalent allWorlds present teaches true (name present aristotle)
      (actualized present teacher true) := by
  refine ⟨?_, fun w _ => ⟨holder w, one_teacher w, rfl⟩, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨_, rfl⟩
      exact one_teacher true
    · exact fun h => ⟨trivial, h.1⟩
  · intro h
    obtain ⟨x, ⟨_, rfl⟩, t⟩ := h false trivial
    exact Person.noConfusion (show aristotle = rival from t)
  · exact role_change allWorlds present teaches (.next .here trivial) (one_teacher false)
      (by intro h; contradiction)
  · exact rigidified allWorlds present teaches (one_teacher true) true

theorem changed_anchor :
    (¬ Equivalent allWorlds present teaches false (name present aristotle)
      (actualized present teacher false)) ∧
    (∀ c, Equivalent allWorlds present teaches c (name present (holder c))
      (actualized present teacher c)) := by
  constructor
  · intro eq
    have test := (eq (.same aristotle)).mp ⟨trivial, rfl⟩
    exact Person.noConfusion (show aristotle = rival from test.2.1)
  · exact (across_contexts allWorlds present teaches holder teacher (fun _ => trivial)).mpr one_teacher

def transient : Term Bool Person := fun w x => w = true ∨ x = rival

theorem existence_boundary :
    (∀ w, holds allWorlds transient teaches (description teacher) w (guarded aristotle)) ∧
    ¬ Equivalent allWorlds transient teaches true (name transient aristotle)
      (description teacher) ∧
    (¬ holds allWorlds transient teaches (name transient aristotle) false (.same aristotle)) ∧
    Equivalent allWorlds transient teaches true (name transient aristotle)
      (actualized transient teacher true) := by
  refine ⟨?_, role_change allWorlds transient teaches (.next .here trivial)
    (one_teacher false) (by intro h; contradiction), ?_,
    rigidified allWorlds transient teaches (one_teacher true) true⟩
  · intro w
    apply (implication _ _ _ _ _ _ _).mpr
    rintro (rfl | impossible)
    · exact one_teacher true
    · contradiction
  · intro h
    rcases h.1 with e | e <;> contradiction

end Reconstruction

end Philosophy.Arguments.Naming
end
