module

public import Std

/-!
# Hegel — Being, nothing and becoming

If pure being and pure nothing share every listed determination, can those descriptions
distinguish coming to be from ceasing to be?
-/

@[expose] public section
namespace Philosophy.Arguments.Becoming

/-!
Hegel, Science of Logic, Being §§132–134, 147–151, 176–183.
Separate content, endorsement of nominalized statements, and ordered roles.
No object-language conflict is a conjunction of a Lean proposition and its denial.
-/
namespace Reconstruction
variable {X D K : Type}

/-- The profile records which determinations are supplied, not the truth
of all predicates in the metalanguage. A negative determination can be a key. -/
def Bare (v : X → K → Prop) (x : X) := ∀ k, ¬ v x k

theorem pure_agreement (v : X → K → Prop) (b n : X) (hb : Bare v b) (hn : Bare v n) :
    v b = v n := by
  funext k
  exact propext (iff_of_false (hb k) (hn k))

/-- Endorsement of the two states of affairs "a is" and "a is not".
These are independent signs of *one* predication in the LP reading. -/
def Congruent (v : X → D) (t : X → Prop) :=
  ∀ x y, v x = v y → (t x ↔ t y)

def ForcesBoth (v : X → D) (b n : X) :=
  ∀ t, Congruent v t → (t b ∨ t n) → t b ∧ t n

/-- Priest's substitutivity step and its converse. If the contents are
distinct, even the test for the first content refutes universal forcing. -/
theorem forces_both_iff (v : X → D) (b n : X) :
    ForcesBoth v b n ↔ v b = v n := by
  constructor
  · intro all
    have test : Congruent v (fun x => v b = v x) := by
      intro x y eq
      change v b = v x ↔ v b = v y
      rw [eq]
    exact (all _ test (.inl rfl)).2
  · intro same t stable covered
    have iff := stable b n same
    exact covered.elim (fun h => ⟨h, iff.mp h⟩) (fun h => ⟨iff.mpr h, h⟩)

theorem priest_step (v : X → K → Prop) (b n : X) (hb : Bare v b) (hn : Bare v n)
    (t : X → Prop) (identity : Congruent v t) (coverage : t b ∨ t n) :
    t b ∧ t n :=
  (forces_both_iff v b n).mpr (pure_agreement v b n hb hn) t identity coverage

/-- With no coverage premise there is an equally congruent gap. -/
theorem neither_available (v : X → D) (b n : X) :
    ∃ t, Congruent v t ∧ ¬ t b ∧ ¬ t n :=
  ⟨fun _ => False, fun _ _ _ => Iff.rfl, id, id⟩

/-- A relation implemented by comparing only contents. -/
def OnContents (v : X → D) (r : X → X → Prop) :=
  ∃ f : D → D → Prop, ∀ x y, r x y ↔ f (v x) (v y)

/-- Even a nonlocal rule using the entire profiles cannot model a
proper passage between equivalent endpoints if it also excludes rest. -/
theorem no_pure_passage (v : X → D) (r : X → X → Prop)
    (ext : OnContents v r) (proper : ∀ x, ¬ r x x)
    (x y : X) (same : v x = v y) : ¬ r x y := by
  obtain ⟨f, reads⟩ := ext
  intro h
  have edge := (reads x y).mp h
  rw [← same] at edge
  exact proper x ((reads x x).mpr edge)

/-- A general condition for reporting direction correctly from the
content at the two ends. The two acts of reading come in opposite order. -/
def ReadsDirection (v : X → D) (b n : X) :=
  ∃ f : D → D → Bool, f (v b) (v n) = false ∧ f (v n) (v b) = true

theorem direction_iff (v : X → D) (b n : X) :
    ReadsDirection v b n ↔ v b ≠ v n := by
  constructor
  · rintro ⟨f, out, back⟩ same
    rw [same] at out back
    exact Bool.noConfusion (out.symm.trans back)
  · intro diff
    classical
    refine ⟨fun x _ => decide (x ≠ v b), ?_, ?_⟩
    · simp
    · exact decide_eq_true (Ne.symm diff)

/-- The same profile identification that compels the LP overlap
blocks any extraction of the two directions from profiles alone. -/
theorem tension (v : X → D) (b n : X) :
    ForcesBoth v b n ↔ ¬ ReadsDirection v b n := by
  rw [forces_both_iff, direction_iff]
  exact Classical.not_not.symm

/-! Now enrich the description with the roles in §178. These are two
roles in a conceptual articulation, not instants of physical time. -/

inductive Role where
  | being | nothing
  deriving DecidableEq
open Role

def other : Role → Role
  | being => nothing
  | nothing => being

theorem reversed (x : Role) : other (other x) = x ∧ other x ≠ x := by
  cases x <;> decide

/-- One genuine departure, no self-passage and neither role privileged
under interchange. The last two conditions alone allow the empty relation. -/
def Movement (r : Role → Role → Prop) :=
  (∃ x y, r x y) ∧ (∀ x, ¬ r x x) ∧ (∀ x y, r x y → r (other x) (other y))

theorem movement_iff (r : Role → Role → Prop) :
    Movement r ↔ ∀ x y, r x y ↔ y = other x := by
  constructor
  · rintro ⟨⟨a, b, h⟩, proper, dual⟩
    have both : r being nothing ∧ r nothing being := by
      cases a <;> cases b
      · exact False.elim (proper _ h)
      · exact ⟨h, dual _ _ h⟩
      · exact ⟨dual _ _ h, h⟩
      · exact False.elim (proper _ h)
    intro x y
    cases x <;> cases y <;> simp [other, proper, both.1, both.2]
  · intro exactEdges
    refine ⟨⟨being, nothing, (exactEdges _ _).mpr rfl⟩, ?_, ?_⟩
    · intro x h
      exact (reversed x).2 ((exactEdges _ _).mp h).symm
    · intro x y h
      exact (exactEdges _ _).mpr (congrArg other ((exactEdges _ _).mp h))

/-- A full two-way movement can be recovered on the content space
precisely when the two roles carry distinguishable contents. -/
theorem movement_on_contents_iff (v : Role → D) (r : Role → Role → Prop)
    (motion : Movement r) : OnContents v r ↔ v being ≠ v nothing := by
  have exactEdges := (movement_iff r).mp motion
  constructor
  · intro ext same
    exact no_pure_passage v r ext motion.2.1 being nothing same
      ((exactEdges _ _).mpr rfl)
  · intro diff
    refine ⟨fun x y => x ≠ y, ?_⟩
    intro x y
    rw [exactEdges]
    cases x <;> cases y <;> simp [other, diff, Ne.symm diff]

theorem movement_vs_substitution (v : Role → D) (r : Role → Role → Prop)
    (motion : Movement r) :
    ForcesBoth v being nothing ↔ ¬ OnContents v r := by
  rw [movement_on_contents_iff v r motion, forces_both_iff]
  exact Classical.not_not.symm

/-- On the role reading, identify the two endpoints. The image of the
movement is exactly one loop, with neither a privileged direction nor
a way to distinguish its two ends. -/
theorem stable_image (v : Role → D) (same : v being = v nothing)
    (r : Role → Role → Prop) (motion : Movement r) (u w : D) :
    (∃ x y, r x y ∧ v x = u ∧ v y = w) ↔ u = v being ∧ w = v being := by
  have constant (x) : v x = v being := by cases x; rfl; exact same.symm
  constructor
  · rintro ⟨x, y, _, rfl, rfl⟩
    exact ⟨constant x, constant y⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨⟨x, y, h⟩, _⟩ := motion
    exact ⟨x, y, h, constant x, constant y⟩

def blank (_ : Role) (_ : Nat) : Prop := False
def pass (x y : Role) := y = other x
def still (_ _ : Role) := False

/-- The presence and absence roles can differ on endorsement even with
empty profiles. The price is failure of truth substitution at that level. -/
theorem distinct_roles :
    Bare blank being ∧ Bare blank nothing ∧ Movement pass ∧
    ReadsDirection id being nothing ∧ ¬ Congruent blank (fun x => x = being) := by
  refine ⟨fun _ => id, fun _ => id, (movement_iff _).mpr (fun _ _ => Iff.rfl),
    (direction_iff id _ _).mpr (by decide), ?_⟩
  intro cong
  have falseEq := (cong being nothing rfl).mp rfl
  cases falseEq

/-- Identical endorsements and indeterminacy admit both motion and
stasis. A two-way passage still requires the additional relational rule. -/
theorem static_overlap :
    ForcesBoth blank being nothing ∧
    (∃ t, Congruent blank t ∧ t being ∧ t nothing) ∧
    ¬ Movement still ∧ Movement pass ∧ ¬ OnContents blank pass := by
  refine ⟨(forces_both_iff _ _ _).mpr rfl, ⟨fun _ => True, fun _ _ _ => Iff.rfl, trivial,
    trivial⟩, ?_, distinct_roles.2.2.1, ?_⟩
  · rintro ⟨⟨_, _, h⟩, _⟩
    exact h
  · intro ext
    exact no_pure_passage blank pass ext distinct_roles.2.2.1.2.1 being nothing rfl rfl

/-! A different reading of the connection between the judgments in
§§147–150. Start with a set of endorsed roles. Keep every commitment
common to all extensions that respect substitution. -/

def close (v : X → D) (seed : X → Prop) (x : X) : Prop :=
  ∀ t, Congruent v t → (∀ y, seed y → t y) → t x

/-- The smallest extension closed under substitution consists exactly
of the roles sharing a profile with some member of the starting set. -/
theorem close_iff (v : X → D) (seed : X → Prop) (x : X) :
    close v seed x ↔ ∃ y, seed y ∧ v y = v x := by
  constructor
  · intro h
    let reached := fun z => ∃ y, seed y ∧ v y = v z
    have stable : Congruent v reached := by
      intro a b same
      simp only [reached, same]
    exact h reached stable (fun y hy => ⟨y, hy, rfl⟩)
  · rintro ⟨y, start, same⟩ t stable covers
    exact (stable y x same).mp (covers y start)

theorem close_idempotent (v : X → D) (seed : X → Prop) :
    close v (close v seed) = close v seed := by
  funext x
  apply propext
  constructor
  · intro twice t stable covers
    exact twice t stable (fun _ already => already t stable covers)
  · exact fun already _ _ covers => covers x already

def alone (x : X) : X → Prop := fun y => y = x
def gained (v : X → D) (x y : X) := close v (alone x) y ∧ ¬ alone x y

theorem from_one (v : X → D) (x y : X) :
    close v (alone x) y ↔ v x = v y := by
  simp [close_iff, alone]

/-- The result of closing a singleton forgets which role supplied the
initial commitment precisely when the two profiles coincide. -/
theorem same_closure (v : X → D) (x y : X) :
    close v (alone x) = close v (alone y) ↔ v x = v y := by
  constructor
  · intro same
    apply (from_one v x y).mp
    rw [same]
    exact (from_one v y y).mpr rfl
  · intro same
    funext z
    apply propext
    rw [from_one, from_one, same]

/-- Count a passage from x to y when starting with x alone commits
one to y as well. No premise here postulates a departure or symmetry. -/
theorem generated_iff (v : Role → D) :
    Movement (gained v) ↔ v being = v nothing := by
  rw [movement_iff]
  constructor
  · intro edges
    exact (from_one v being nothing).mp ((edges being nothing).mpr rfl).1
  · intro same x y
    rw [gained, from_one]
    cases x <;> cases y <;> simp [alone, other, same]

/-- The two directions compare two different starting judgments. If
instead we retain the result, another application adds nothing. -/
theorem retaining_both (v : Role → D) (same : v being = v nothing) :
    (∀ x y, gained v x y ↔ pass x y) ∧
    (∀ x y, close v (alone x) y) ∧
    ¬ ReadsDirection (fun x => close v (alone x)) being nothing ∧
    (∀ x, ¬ ∃ y, close v (close v (alone x)) y ∧ ¬ close v (alone x) y) := by
  have edges := (movement_iff _).mp ((generated_iff v).mpr same)
  refine ⟨edges, ?_, ?_, ?_⟩
  · intro x y
    rw [from_one]
    cases x <;> cases y <;> simp [same]
  · exact fun reads => (direction_iff _ _ _).mp reads ((same_closure _ _ _).mpr same)
  · intro x
    rw [close_idempotent]
    exact fun ⟨_, yes, no⟩ => no yes

end Reconstruction

end Philosophy.Arguments.Becoming
end
