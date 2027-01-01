module

public import Std

/-!
# Which objects does an abstraction principle identify?

Basic Law V compares extensions by agreement at every object. Hume’s
principle compares numbers by one-to-one correspondence. We give the two
operators a common domain of finite concepts, presented by lists without
repetitions. The objects they yield can themselves occur in the lists.

* Roy Cook, SEP, “Frege’s Logic”, §3.3.5. We restrict Frege’s general
  value-ranges to concepts, as in Heck, *The Consistency of Predicative
  Fragments of Frege’s Grundgesetze der Arithmetik* (1996), opening page.
* Neil Tennant, SEP, “Logicism and Neologicism”, §§1.2.2, 1.2.4–5 and 4.3.
  Compare Heck, *Frege’s Principle* (1995), p. 2 of the author’s PDF,
  on deriving arithmetic from Hume’s principle.

These are semantic reconstructions. The roster model below restricts
**concepts** to finite extensions, leaving the domain of objects infinite.
The diagonal argument separately tests arbitrary concept domains. We use
Lean’s natural numbers, lists and induction in the metatheory. This is
neither a derivation of arithmetic from pure logic nor a consistency
proof for any full second-order system.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Abstraction

universe u v

variable {C : Type u} {A : Type v}

/-- A concept presentation c applies to an object x when F c x holds.
Different presentations can apply to exactly the same objects. -/
def LawV (F : C → A → Prop) (ext : C → A) : Prop :=
  ∀ c d, ext c = ext d ↔ ∀ x, F c x ↔ F d x

/-- Read x as belonging to a when a is the extension of some concept
that applies to x. -/
def Member (F : C → A → Prop) (ext : C → A) (x a : A) : Prop :=
  ∃ c, ext c = a ∧ F c x

/-- Just the left-to-right direction of V recovers predication. -/
def Reflects (F : C → A → Prop) (ext : C → A) : Prop :=
  ∀ c d, ext c = ext d → ∀ x, F c x ↔ F d x

variable {F : C → A → Prop} {ext : C → A}

theorem LawV.reflects (law : LawV F ext) : Reflects F ext :=
  fun c d => (law c d).mp

theorem member_iff (h : Reflects F ext) (c : C) (x : A) :
    Member F ext x (ext c) ↔ F c x := by
  constructor
  · rintro ⟨d, e, hd⟩
    exact (h d c e x).mp hd
  · exact fun hc => ⟨c, rfl, hc⟩

/-- A specific comprehension demand, relative to this extension operator. -/
def HasRussell (F : C → A → Prop) (ext : C → A) : Prop :=
  ∃ r, ∀ x, F r x ↔ ¬Member F ext x x

theorem excludes_russell (h : Reflects F ext) : ¬HasRussell F ext := by
  rintro ⟨r, hr⟩
  have loop := (member_iff h r (ext r)).trans (hr (ext r))
  have no : ¬Member F ext (ext r) (ext r) := fun p => loop.mp p p
  exact no (loop.mpr no)

/-- With every predicate available the diagonal always exists, however
extensions are assigned. -/
theorem unrestricted (e : (A → Prop) → A) :
    ¬LawV (fun p x => p x) e := by
  intro law
  exact excludes_russell law.reflects ⟨fun x => ¬Member _ e x x, fun _ => Iff.rfl⟩

/-- The other direction of V alone survives even on all predicates.
The constant code makes false and true indistinguishable. -/
theorem one_direction (a : A) :
    (∀ p q : A → Prop, (∀ x, p x ↔ q x) → (fun _ => a) p = (fun _ => a) q) ∧
    ¬Reflects (fun (p : A → Prop) x => p x) (fun _ => a) := by
  refine ⟨fun _ _ _ => rfl, fun h => ?_⟩
  exact (h (fun _ => True) (fun _ => False) rfl a).mp trivial

/-- Each member of the represented concept occurs exactly once. -/
structure Roster (A : Type v) where
  items : List A
  distinct : items.Nodup

def applies (r : Roster A) (x : A) : Prop := x ∈ r.items

namespace Extensions

/-- Set bit i for each member i. The order of entry is irrelevant. -/
def bits : List Nat → Nat
  | [] => 0
  | i :: rest => (2 ^ i) ||| bits rest

def code (r : Roster Nat) : Nat := bits r.items

theorem read_bit (xs : List Nat) (i : Nat) :
    (bits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons j xs ih =>
    simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    rw [eq_comm (a := j)]

theorem code_law : LawV applies code := by
  intro r s
  constructor
  · intro e i
    unfold applies
    rw [← read_bit, ← read_bit, show bits r.items = bits s.items from e]
  · intro agree
    apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr ((read_bit _ i).trans
      ((agree i).trans (read_bit _ i).symm))

/-- In a table of keys, reversing the rows preserves the extension.
Replacing one key changes it. Both presentations allow a lookup. -/
theorem lookup :
    let a : Roster Nat := ⟨[0, 4], by decide⟩
    let b : Roster Nat := ⟨[4, 0], by decide⟩
    let c : Roster Nat := ⟨[4, 8], by decide⟩
    code a = code b ∧ code a ≠ code c ∧
      Member applies code 0 (code b) ∧ ¬Member applies code 0 (code c) := by
  dsimp only
  rw [member_iff code_law.reflects, member_iff code_law.reflects]
  unfold applies
  decide

/-- Swap the names of two extension objects. -/
def swap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

theorem swapped_law : LawV applies (swap ∘ code) := by
  have undo (n : Nat) : swap (swap n) = n := by
    match n with
    | 0 | 1 | _+2 => rfl
  intro r s
  rw [← code_law r s]
  constructor
  · intro e
    simpa only [Function.comp_apply, undo] using congrArg swap e
  · exact fun e => congrArg swap e

/-- The extension of “is object 0” can belong to itself. Both assignments
exclude the Russell concept. Self-membership alone causes no contradiction. -/
theorem self_membership :
    let r : Roster Nat := ⟨[0], by decide⟩
    ¬Member applies code (code r) (code r) ∧
    Member applies (swap ∘ code) ((swap ∘ code) r) ((swap ∘ code) r) ∧
    ¬HasRussell applies code ∧ ¬HasRussell applies (swap ∘ code) := by
  dsimp only
  rw [member_iff code_law.reflects, member_iff swapped_law.reflects]
  exact ⟨by simp [applies, code, bits], by simp [applies, code, bits, swap],
    excludes_russell code_law.reflects, excludes_russell swapped_law.reflects⟩

end Extensions

/-- A table of pairs witnesses a one-to-one correspondence. Each
projection lists the entire corresponding roster in some order.
No object can have two partners since the rosters have no duplicates. -/
def Matched (r s : Roster A) : Prop :=
  ∃ pairs : List (A × A),
    (pairs.map Prod.fst).Perm r.items ∧ (pairs.map Prod.snd).Perm s.items

theorem matched_iff (r s : Roster A) : Matched r s ↔ r.items.length = s.items.length := by
  constructor
  · rintro ⟨pairs, hr, hs⟩
    rw [← hr.length_eq, ← hs.length_eq, List.length_map, List.length_map]
  · intro h
    refine ⟨r.items.zip s.items, ?_, ?_⟩
    · rw [List.map_fst_zip (Nat.le_of_eq h)]
    · rw [List.map_snd_zip (Nat.le_of_eq h.symm)]

/-- Hume’s principle restricted to the finite concepts represented here. -/
def Hume (num : Roster A → A) : Prop :=
  ∀ r s, num r = num s ↔ Matched r s

namespace Numbers

variable {num : Roster A → A}

theorem same_iff (hp : Hume num) (r s : Roster A) :
    num r = num s ↔ r.items.length = s.items.length :=
  (hp r s).trans (matched_iff r s)

def count (r : Roster Nat) : Nat := r.items.length

theorem count_hume : Hume count := fun r s => (matched_iff r s).symm

/-- Seat two guests in two chairs. Number identity holds under every
allowed numbering, even though the extensions must differ under V. -/
theorem seating (nu e : Roster Nat → Nat) (hp : Hume nu) (law : LawV applies e) :
    let guests : Roster Nat := ⟨[7, 9], by decide⟩
    let chairs : Roster Nat := ⟨[1, 2], by decide⟩
    nu guests = nu chairs ∧ e guests ≠ e chairs := by
  dsimp only
  refine ⟨(hp _ _).mpr ⟨[(7, 2), (9, 1)], .refl _, List.Perm.swap _ _ _⟩, ?_⟩
  intro equal
  have := (law _ _).mp equal 7
  simp [applies] at this

/-- A list of earlier number objects. Its invariant records why the
number of this list cannot be present yet. -/
structure Stage (nu : Roster A → A) where
  roster : Roster A
  earlier : ∀ x ∈ roster.items, ∃ r, r.items.length < roster.items.length ∧ x = nu r

theorem fresh (hp : Hume num) (s : Stage num) : num s.roster ∉ s.roster.items := by
  intro mem
  obtain ⟨r, lt, same⟩ := s.earlier _ mem
  exact (Nat.ne_of_lt lt) ((same_iff hp _ _).mp same).symm

def add (x : A) (r : Roster A) (h : x ∉ r.items) : Roster A :=
  ⟨x :: r.items, List.nodup_cons.mpr ⟨h, r.distinct⟩⟩

/-- Begin with the empty roster. At each step adjoin its own number.
The supply of new objects follows from HP even for unknown A. -/
def stage (hp : Hume num) : Nat → Stage num
  | 0 => ⟨⟨[], by simp⟩, by simp⟩
  | n+1 =>
    let s := stage hp n
    ⟨add (num s.roster) s.roster (fresh hp s), by
      intro x hx
      simp only [add, List.mem_cons, List.length_cons] at *
      rcases hx with e | mem
      · exact ⟨s.roster, Nat.lt_succ_self _, e⟩
      obtain ⟨r, lt, e⟩ := s.earlier _ mem
      exact ⟨r, Nat.lt_succ_of_lt lt, e⟩⟩

theorem stage_length (hp : Hume num) (n : Nat) :
    (stage hp n).roster.items.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

def numeral (hp : Hume num) (n : Nat) : A := num (stage hp n).roster

theorem numeral_eq_iff (hp : Hume num) (i j : Nat) :
    numeral hp i = numeral hp j ↔ i = j := by
  rw [numeral, numeral, same_iff hp, stage_length, stage_length]

/-- Even with the concepts restricted to finite rosters, no finite
list contains all their number objects. -/
theorem no_finite_inventory (hp : Hume num) (xs : List A) : ¬∀ r, num r ∈ xs := by
  intro all
  let s := (stage hp (xs.length+1)).roster
  have sub : s.items ⊆ xs := by
    intro x hx
    obtain ⟨r, _, rfl⟩ := (stage hp (xs.length+1)).earlier x hx
    exact all r
  have bound := s.distinct.length_le_of_subset sub
  change (stage hp (xs.length+1)).roster.items.length ≤ xs.length at bound
  rw [stage_length] at bound
  exact (Nat.not_succ_le_self _) bound

/-- A witness to immediate succession adds a single new object. -/
def Next (nu : Roster A → A) (x y : A) : Prop :=
  ∃ (r : Roster A) (a : A) (h : a ∉ r.items), x = nu r ∧ y = nu (add a r h)

/-- Every such witness gives one of the canonical steps and each step
has a witness. This also excludes a predecessor of the empty count. -/
theorem next_iff (hp : Hume num) (x y : A) :
    Next num x y ↔ ∃ n, x = numeral hp n ∧ y = numeral hp (n+1) := by
  constructor
  · rintro ⟨r, a, h, rfl, rfl⟩
    refine ⟨r.items.length, ?_, ?_⟩
    · rw [numeral, same_iff hp, stage_length]
    · rw [numeral, same_iff hp, stage_length]
      rfl
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨(stage hp n).roster, numeral hp n, fresh hp _, rfl, rfl⟩

/-- Induction along this graph covers the full range of number terms.
The induction used in the proof belongs to Lean. -/
theorem number_induction (hp : Hume num) (P : A → Prop)
    (base : P (numeral hp 0)) (step : ∀ x y, Next num x y → P x → P y) :
    ∀ r, P (num r) := by
  have chain (n : Nat) : P (numeral hp n) := by
    induction n with
    | zero => exact base
    | succ n ih => exact step _ _ ((next_iff hp _ _).mpr ⟨n, rfl, rfl⟩) ih
  intro r
  have e : num r = numeral hp r.items.length := by
    rw [numeral, same_iff hp, stage_length]
  rw [e]
  exact chain _

/-- Change the interpretation of number while holding every object and
concept fixed. Reserve the first three object labels for non-numbers. -/
def shifted (r : Roster Nat) : Nat := count r + 3

theorem shifted_hume : Hume shifted := by
  intro r s
  rw [matched_iff]
  simp [shifted, count]

/-- The label 2 stands for a fixed individual, “Caesar”. In the first
model Caesar is the number of a pair. In the second he numbers nothing.
Both models agree on equality of the numbers of any two fixed rosters. -/
theorem caesar :
    Hume count ∧ Hume shifted ∧
    count ⟨[7, 9], by decide⟩ = 2 ∧ (∀ r, shifted r ≠ 2) ∧
    ∀ r s, count r = count s ↔ shifted r = shifted s := by
  refine ⟨count_hume, shifted_hume, rfl, ?_, fun r s =>
    (count_hume r s).trans (shifted_hume r s).symm⟩
  intro r
  unfold shifted
  omega

/-- Count the distinct objects among Caesar and the number of a pair.
The roster can now change when the interpretation of number changes. -/
def together (nu : Roster Nat → Nat) : Roster Nat :=
  let k := nu ⟨[7, 9], by decide⟩
  if h : k = 2 then ⟨[2], by decide⟩ else ⟨[2, k], by simp [Ne.symm h]⟩

theorem nested :
    count (together count) = count ⟨[2], by decide⟩ ∧
    shifted (together shifted) ≠ shifted ⟨[2], by decide⟩ := by
  decide

end Numbers

end Philosophy.Logic.Studies.Abstraction
end
