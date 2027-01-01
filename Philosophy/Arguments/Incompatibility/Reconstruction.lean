module

public import Std

/-!
# Brandom — Incompatibility and inference

Can a list of incompatible pairs preserve every inference when three claims clash only
together?
-/

@[expose] public section
namespace Philosophy.Arguments.Incompatibility

/-! Brandom and Aker's incompatibility semantics. Left sides and testing
    contexts are sets. Right sides are finite lists, read disjunctively. -/
namespace Reconstruction
variable {A : Type}

abbrev Ctx (A : Type) := A → Prop
abbrev Rule (A : Type) := Ctx A → Prop
def sub (X Y : Ctx A) := ∀ a, X a → Y a
def nilC : Ctx A := fun _ => False
def one (a : A) : Ctx A := fun x => x = a
def plus (X Y : Ctx A) : Ctx A := fun x => X x ∨ Y x
def pair (a b : A) := plus (one a) (one b)
def listed (xs : List A) : Ctx A := fun x => x ∈ xs

def Persists (B : Rule A) := ∀ {X Y}, sub X Y → B X → B Y
def Finitary (B : Rule A) := ∀ X, B X → ∃ xs, sub (listed xs) X ∧ B (listed xs)
def Entails (B : Rule A) (X : Ctx A) (Y : List A) :=
  ∀ Z, (∀ p ∈ Y, B (plus Z (one p))) → B (plus Z X)

theorem ctx_eq {X Y : Ctx A} (h : ∀ p, X p ↔ Y p) : X = Y :=
  funext fun p => propext (h p)

theorem swap (X Y : Ctx A) : plus X Y = plus Y X :=
  ctx_eq fun _ => or_comm

theorem with_nil (X : Ctx A) : plus nilC X = X :=
  ctx_eq fun _ => Iff.of_eq (false_or _)

theorem with_self (X : Ctx A) : plus X X = X :=
  ctx_eq fun _ => Iff.of_eq (or_self _)

theorem empty_out {B : Rule A} (up : Persists B) (X : Ctx A) :
    Entails B X [] ↔ B X := by
  constructor
  · intro h
    have t := h nilC (by simp)
    rwa [with_nil] at t
  · exact fun h _ _ => up (fun _ x => .inr x) h

theorem singleton (B : Rule A) (X : Ctx A) (p : A) :
    Entails B X [p] ↔ ∀ Z, B (plus Z (one p)) → B (plus Z X) := by
  constructor
  · intro h Z hz
    apply h
    intro q hq
    have eq := List.mem_singleton.mp hq
    exact eq.symm ▸ hz
  · exact fun h Z hz => h Z (hz p (List.mem_singleton_self _))

theorem coherent_test {B : Rule A} (up : Persists B) (X : Ctx A) (Y : List A) :
    Entails B X Y ↔
      ∀ W, sub X W → ¬ B W → ∃ p ∈ Y, ¬ B (plus W (one p)) := by
  constructor
  · intro h W hw good
    apply Classical.byContradiction
    intro no
    have each (p : A) (hp : p ∈ Y) : B (plus W (one p)) :=
      Classical.byContradiction (fun n => no ⟨p, hp, n⟩)
    exact good (up (fun a ha => Or.elim ha id (hw a)) (h W each))
  · intro h Z hz
    apply Classical.byContradiction
    intro no
    obtain ⟨p, hp, ok⟩ := h (plus Z X) (fun _ x => .inr x) no
    exact ok (up (fun _ hx => Or.imp .inl id hx) (hz p hp))

/-- Resolve every disjunct of the intermediate conclusion using a
    common extra context W. This includes the case of no disjuncts. -/
theorem cut {B : Rule A} {X W : Ctx A} {Y U : List A} (h : Entails B X Y)
    (k : ∀ y ∈ Y, Entails B (plus W (one y)) U) :
    Entails B (plus X W) U := by
  intro Z hz
  have t : B (plus (plus Z W) X) := by
    apply h
    intro y hy
    have step := k y hy Z hz
    have assoc : plus (plus Z W) (one y) = plus Z (plus W (one y)) :=
      ctx_eq fun _ => or_assoc
    rwa [assoc]
  have exch : plus Z (plus X W) = plus (plus Z W) X :=
    ctx_eq fun _ => (or_congr Iff.rfl or_comm).trans or_assoc.symm
  rwa [exch]

/-- Keep just conflicts between two sentences, allowing repetitions. -/
def binary (B : Rule A) : Rule A := fun X =>
  ∃ a b, X a ∧ X b ∧ B (pair a b)

theorem binary_persists (B : Rule A) : Persists (binary B) := by
  rintro X Y inc ⟨a, b, ha, hb, clash⟩
  exact ⟨a, b, inc a ha, inc b hb, clash⟩

theorem contained {B : Rule A} (up : Persists B) {X : Ctx A} :
    binary B X → B X := by
  rintro ⟨a, b, ha, hb, clash⟩
  apply up _ clash
  rintro x (rfl | rfl)
  · exact ha
  · exact hb

theorem retains_pairs {B : Rule A} (up : Persists B) (a b : A) :
    binary B (pair a b) ↔ B (pair a b) :=
  ⟨contained up, fun h => ⟨a, b, .inl rfl, .inr rfl, h⟩⟩

theorem all_consequences {B : Rule A} (up : Persists B) :
    (∀ X Y, Entails B X Y ↔ Entails (binary B) X Y) ↔
    (∀ X, B X → binary B X) := by
  constructor
  · exact fun h X b => (empty_out (binary_persists B) X).mp
      ((h X []).mp ((empty_out up X).mpr b))
  · intro h
    have eq : B = binary B := funext fun X => propext ⟨h X, contained up⟩
    exact fun X Y => iff_of_eq (congrArg (fun C => Entails C X Y) eq)

/-- If X is incoherent but has no conflicting pair, agreement on *single*
    conclusions forces each member of X to be a consequence of nothing. -/
theorem forced_member {B : Rule A} (up : Persists B)
    (agree : ∀ X p, Entails B X [p] ↔ Entails (binary B) X [p])
    {X : Ctx A} (bad : B X) (ok : ¬ binary B X) {p : A} (hp : X p) :
    Entails B nilC [p] := by
  have noConflict (q : A) : ¬ B (pair p q) := by
    intro clash
    have vac : Entails B X [q] := fun _ _ => up (fun _ h => .inr h) bad
    have toQ := (singleton _ X q).mp ((agree X q).mp vac)
    have hit := toQ (one p) ((retains_pairs up p q).mpr clash)
    apply ok
    apply binary_persists B _ hit
    rintro a (rfl | h)
    · exact hp
    · exact h
  apply (agree _ _).mpr
  refine (singleton (binary B) nilC p).mpr ?_
  rintro Z ⟨a, b, ha, hb, clash⟩
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact ⟨a, b, .inl ha, .inl hb, clash⟩
    · exact False.elim (noConflict a (by unfold pair; rw [swap]; exact clash))
  · exact False.elim (noConflict b clash)

theorem strip (B : Rule A) (xs : List A)
    (free : ∀ p ∈ xs, Entails B nilC [p]) (bad : B (listed xs)) : B nilC := by
  induction xs with
  | nil =>
    have h : listed ([] : List A) = nilC := ctx_eq (by simp [listed, nilC])
    rwa [h] at bad
  | cons a xs ih =>
    have e : listed (a :: xs) = plus (listed xs) (one a) :=
      ctx_eq fun _ => List.mem_cons.trans or_comm
    rw [e] at bad
    have step := (singleton B nilC a).mp (free a (List.mem_cons_self ..)) _ bad
    rw [swap, with_nil] at step
    exact ih (fun p hp => free p (List.mem_cons_of_mem _ hp)) step

/-- In the finitary case even single-conclusion judgments detect loss.
    The empty set is assumed coherent. No falsum constant is required. -/
theorem single_consequences {B : Rule A} (up : Persists B) (fin : Finitary B)
    (start : ¬ B nilC) :
    (∀ X p, Entails B X [p] ↔ Entails (binary B) X [p]) ↔
    (∀ X, B X → binary B X) := by
  constructor
  · intro agree X bad
    apply Classical.byContradiction
    intro ok
    obtain ⟨xs, subset, conflict⟩ := fin X bad
    exact start (strip B xs (fun p hp => forced_member up agree bad ok (subset p hp)) conflict)
  · exact fun h X p => (all_consequences up).mpr h X [p]

/-! Pair tests in a *richer vocabulary* can have quite different power.
    Brandom and Aker's CI makes one formula represent a whole finite context. -/
def Conjoins (B : Rule A) (fuse : A → A → A) :=
  ∀ Z p q, B (plus Z (one (fuse p q))) ↔ B (plus Z (pair p q))

def pack (fuse : A → A → A) (a : A) : List A → A
  | [] => a
  | p :: ps => pack fuse (fuse a p) ps

theorem packing {B : Rule A} {fuse : A → A → A} (ci : Conjoins B fuse)
    (Z : Ctx A) (a : A) (xs : List A) :
    B (plus Z (one (pack fuse a xs))) ↔ B (plus Z (listed (a :: xs))) := by
  induction xs generalizing a with
  | nil =>
    have e : listed [a] = one a := ctx_eq fun _ => List.mem_singleton
    rw [e, pack]
  | cons p ps ih =>
    have move (b : A) : plus Z (listed (b :: ps)) = plus (plus Z (listed ps)) (one b) :=
      ctx_eq fun _ => (or_congr Iff.rfl (List.mem_cons.trans or_comm)).trans or_assoc.symm
    have move2 : plus Z (listed (a :: p :: ps)) = plus (plus Z (listed ps)) (pair a p) := by
      apply ctx_eq
      intro x
      simp only [plus, listed, List.mem_cons, pair, one]
      exact (or_congr Iff.rfl (or_assoc.symm.trans or_comm)).trans or_assoc.symm
    rw [pack, ih, move, ci, move2]

theorem from_pairs {B C : Rule A} {fuse : A → A → A}
    (bi : Conjoins B fuse) (ci : Conjoins C fuse)
    (up : Persists C) (fin : Finitary B) (start : ¬ B nilC)
    (same : ∀ a b, B (pair a b) ↔ C (pair a b)) (X : Ctx A) (bad : B X) : C X := by
  obtain ⟨xs, subX, hb⟩ := fin X bad
  cases xs with
  | nil =>
    have h : listed ([] : List A) = nilC := ctx_eq (by simp [listed, nilC])
    exact False.elim (start (h ▸ hb))
  | cons a xs =>
    apply up subX
    have test := same (pack fuse a xs) (pack fuse a xs)
    unfold pair at test
    rw [with_self] at test
    have b := packing bi nilC a xs
    have c := packing ci nilC a xs
    rw [with_nil, with_nil] at b c
    exact c.mp (test.mp (b.mpr hb))

theorem enriched_recovery {B C : Rule A} {fuse : A → A → A}
    (bi : Conjoins B fuse) (ci : Conjoins C fuse)
    (bu : Persists B) (cu : Persists C) (bf : Finitary B) (cf : Finitary C)
    (b0 : ¬ B nilC) (c0 : ¬ C nilC) (same : ∀ a b, B (pair a b) ↔ C (pair a b)) :
    B = C :=
  funext fun X => propext ⟨from_pairs bi ci cu bf b0 same X,
    from_pairs ci bi bu cf c0 (fun x y => (same x y).symm) X⟩

/-! An infinitary boundary. Adding one numeral never turns a bounded
    set into an unbounded set, yet the whole set of naturals is unbounded. -/
def unbounded : Rule Nat := fun X => ∀ n, ∃ m, n < m ∧ X m

theorem infinitary :
    Persists unbounded ∧ ¬ unbounded nilC ∧
    (∀ X p, Entails unbounded X [p] ↔ Entails (binary unbounded) X [p]) ∧
    ¬ Finitary unbounded := by
  have up : Persists unbounded := by
    intro X Y subX h n
    obtain ⟨m, big, hx⟩ := h n
    exact ⟨m, big, subX _ hx⟩
  have start : ¬ unbounded nilC := fun h => by
    obtain ⟨_, _, absurd⟩ := h 0
    exact absurd
  have small (X : Ctx Nat) : ¬ binary unbounded X := by
    rintro ⟨a, b, _, _, h⟩
    obtain ⟨m, big, hm⟩ := h (a+b)
    rcases hm with rfl | rfl <;> omega
  have agree (X : Ctx Nat) (p : Nat) :
      Entails unbounded X [p] ↔ Entails (binary unbounded) X [p] := by
    constructor
    · exact fun _ Z h => False.elim (small _ (h p (List.mem_singleton_self _)))
    · intro _ Z h n
      obtain ⟨m, big, hm⟩ := h p (List.mem_singleton_self _) (n+p)
      rcases hm with z | rfl
      · exact ⟨m, by omega, .inl z⟩
      · omega
  have all : unbounded (fun _ => True) := fun n => ⟨n+1, Nat.lt_succ_self n, trivial⟩
  exact ⟨up, start, agree, fun f => small _ ((single_consequences up f start).mp agree _ all)⟩

/-! One vocabulary containing both of Brandom's examples. The fruit
    and animal classifications are separate tests. The clauses below
    explicitly list the forbidden combinations, not the inferences. -/
inductive Claim where
  | cat | mammal | reptile | dog
  | berry | red | ripe | unripe

open Claim

def clashes : Rule Claim := fun X =>
  (X reptile ∧ (X cat ∨ X mammal ∨ X dog)) ∨
  (X dog ∧ X cat) ∨ (X berry ∧ X red ∧ X ripe) ∨ (X ripe ∧ X unripe)

theorem keeps_clashes : Persists clashes := by
  intro X Y h
  rintro (⟨r, c⟩ | ⟨d, c⟩ | ⟨b, r, k⟩ | ⟨k, n⟩)
  · exact .inl ⟨h _ r, c.imp (h _) (Or.imp (h _) (h _))⟩
  · exact .inr (.inl ⟨h _ d, h _ c⟩)
  · exact .inr (.inr (.inl ⟨h _ b, h _ r, h _ k⟩))
  · exact .inr (.inr (.inr ⟨h _ k, h _ n⟩))

theorem cat_test :
    Entails clashes (one cat) [mammal] ∧
    ¬ Entails clashes (one mammal) [cat] ∧ ¬ clashes (one cat) := by
  constructor
  · refine (singleton clashes (one cat) mammal).mpr ?_
    intro Z h
    simp [clashes, plus, one] at h ⊢
    exact h.imp id (Or.imp And.left id)
  · refine ⟨fun h => ?_, by simp [clashes, one]⟩
    have fail := (singleton _ _ _).mp h (one dog) (by simp [clashes, plus, one])
    simp [clashes, plus, one] at fail

def tray : Ctx Claim := plus (one berry) (pair red ripe)

theorem triple :
    clashes tray ∧ ¬ binary clashes tray := by
  refine ⟨by simp [clashes, tray, plus, pair, one], ?_⟩
  rintro ⟨a, b, ha, hb, clash⟩
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [clashes, pair, plus, one] at clash

theorem fruit_inference :
    ¬ clashes (pair berry red) ∧ Entails clashes (pair berry red) [unripe] ∧
    ¬ Entails (binary clashes) (pair berry red) [unripe] := by
  refine ⟨by simp [clashes, pair, plus, one], ?_, ?_⟩
  · refine (singleton clashes (pair berry red) unripe).mpr ?_
    intro Z h
    simp [clashes, plus, pair, one] at h ⊢
    exact h.imp id (Or.imp id (fun k => Or.inl (k.elim (fun fruit => fruit.2.2) id)))
  · intro h
    have hit := (singleton _ _ _).mp h (one ripe) ((retains_pairs keeps_clashes _ _).mpr
      (by simp [clashes, pair, plus, one]))
    exact triple.2 (binary_persists clashes (by intro x hx; rcases hx with rfl | rfl | rfl <;>
      simp [tray, pair, plus, one]) hit)

theorem false_positive :
    Entails (binary clashes) nilC [berry] ∧ ¬ Entails clashes nilC [berry] := by
  constructor
  · refine (singleton (binary clashes) nilC berry).mpr ?_
    have quiet (p : Claim) : ¬ clashes (pair berry p) := by
      cases p <;> simp [clashes, pair, plus, one]
    rintro Z ⟨a, b, ha, hb, clash⟩
    rcases ha with ha | rfl
    · rcases hb with hb | rfl
      · exact ⟨a, b, .inl ha, .inl hb, clash⟩
      · exact False.elim (quiet a (by unfold pair; rw [swap]; exact clash))
    · exact False.elim (quiet b clash)
  · intro h
    have fail := (singleton _ _ _).mp h (pair red ripe) (by simp [clashes, pair, plus, one])
    simp [clashes, pair, plus, one, nilC] at fail

/-- Concrete enrichment by finite conjunctions. Each new sentence is a
    list of old sentences. The empty list contributes no commitment. -/
def bundled (B : Rule A) : Rule (List A) :=
  fun S => B (fun p => ∃ xs, S xs ∧ p ∈ xs)

theorem bundle_ci (B : Rule A) : Conjoins (bundled B) List.append := by
  intro Z u v
  unfold bundled
  apply Iff.of_eq
  apply congrArg B
  apply ctx_eq
  intro p
  constructor
  · rintro ⟨xs, (z | e), mem⟩
    · exact ⟨xs, .inl z, mem⟩
    · change xs = u ++ v at e
      rw [e, List.mem_append] at mem
      exact mem.elim (fun mu => ⟨u, .inr (.inl rfl), mu⟩) (fun mv => ⟨v, .inr (.inr rfl), mv⟩)
  · rintro ⟨xs, (z | rfl | rfl), mem⟩
    · exact ⟨xs, .inl z, mem⟩
    · exact ⟨_, .inr rfl, List.mem_append.mpr (.inl mem)⟩
    · exact ⟨_, .inr rfl, List.mem_append.mpr (.inr mem)⟩

theorem bundled_pair (B : Rule A) (xs ys : List A) :
    bundled B (pair xs ys) ↔ B (listed (xs ++ ys)) := by
  unfold bundled
  apply Iff.of_eq
  apply congrArg B
  apply ctx_eq
  intro p
  simp only [listed, List.mem_append]
  constructor
  · rintro ⟨l, (rfl | rfl), h⟩
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨_, .inl rfl, h⟩
    · exact ⟨_, .inr rfl, h⟩

theorem enriched_fruit :
    bundled clashes (pair [berry, red] [ripe]) ∧ ¬ binary clashes tray :=
  ⟨(bundled_pair _ _ _).mpr (by simp [clashes, listed]), triple.2⟩

end Reconstruction

end Philosophy.Arguments.Incompatibility
end
