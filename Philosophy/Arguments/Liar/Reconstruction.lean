module

public import Std

/-!
# Priest — The Liar and dialetheism

Does a sentence denying its own truth have both truth values or neither, and what would let us
prove an arbitrary claim?
-/

@[expose] public section
namespace Philosophy.Arguments.Liar

/-! Recursive sentence definitions. A name points to a finite syntax tree.
    Its truth atom can refer to that name again, or to any other name.
    The recursion below is on syntax, never on the graph of references. -/
namespace Reconstruction
variable {A N : Type}

structure Value where
  yes : Prop
  no : Prop

theorem equal {x y : Value} (p : x.yes ↔ y.yes) (n : x.no ↔ y.no) : x = y := by
  cases x
  cases y
  exact congr (congrArg Value.mk (propext p)) (propext n)

def pos : Value := ⟨True, False⟩
def neg : Value := ⟨False, True⟩
def glut : Value := ⟨True, True⟩
def gap : Value := ⟨False, False⟩
def inv (x : Value) : Value := ⟨x.no, x.yes⟩
def meet (x y : Value) : Value := ⟨x.yes ∧ y.yes, x.no ∨ y.no⟩
def join (x y : Value) : Value := ⟨x.yes ∨ y.yes, x.no ∧ y.no⟩
def dual (x : Value) : Value := ⟨¬x.no, ¬x.yes⟩
def Complete (x : Value) := x.yes ∨ x.no
def Consistent (x : Value) := ¬(x.yes ∧ x.no)
def Below (x y : Value) := (x.yes → y.yes) ∧ (x.no → y.no)

theorem twice (x : Value) : dual (dual x) = x :=
  equal Classical.not_not Classical.not_not

theorem dual_meet (x y : Value) : dual (meet x y) = meet (dual x) (dual y) :=
  equal not_or (by
    constructor
    · intro h
      exact (Classical.em x.yes).elim (fun hx => .inr (fun hy => h ⟨hx, hy⟩)) .inl
    · rintro (h | h) xy
      · exact h xy.1
      · exact h xy.2)

theorem dual_join (x y : Value) : dual (join x y) = join (dual x) (dual y) :=
  equal (by
    constructor
    · intro h
      exact (Classical.em x.no).elim (fun hx => .inr (fun hy => h ⟨hx, hy⟩)) .inl
    · rintro (h | h) xy
      · exact h xy.1
      · exact h xy.2) not_or

theorem reverse {x y : Value} (h : Below x y) : Below (dual y) (dual x) :=
  ⟨fun n t => n (h.2 t), fun n t => n (h.1 t)⟩

theorem between {x y z : Value} (a : Below x y) (b : Below y z) : Below x z :=
  ⟨fun t => b.1 (a.1 t), fun t => b.2 (a.2 t)⟩

theorem coincide {x y : Value} (a : Below x y) (b : Below y x) : x = y :=
  equal ⟨a.1, b.1⟩ ⟨a.2, b.2⟩

inductive Formula (A N : Type) where
  | fact (a : A)
  | truth (i : N)
  | flip (f : Formula A N)
  | both (f g : Formula A N)
  | either (f g : Formula A N)

def mat (f g : Formula A N) := Formula.either (.flip f) g
abbrev Graph (A N : Type) := N → Formula A N
abbrev Table (N : Type) := N → Value

def read (facts : A → Bool) (v : Table N) : Formula A N → Value
  | .fact a => if facts a then pos else neg
  | .truth i => v i
  | .flip p => inv (read facts v p)
  | .both p q => meet (read facts v p) (read facts v q)
  | .either p q => join (read facts v p) (read facts v q)

def Less (v u : Table N) := ∀ i, Below (v i) (u i)
def reflect (v : Table N) : Table N := fun i => dual (v i)

variable (facts : A → Bool) (d : Graph A N)

theorem monotone {v u : Table N} (h : Less v u) (p : Formula A N) :
    Below (read facts v p) (read facts u p) := by
  induction p with
  | fact _ => exact ⟨id, id⟩
  | truth i => exact h i
  | flip _ t => exact ⟨t.2, t.1⟩
  | both _ _ t s => exact ⟨And.imp t.1 s.1, Or.imp t.2 s.2⟩
  | either _ _ t s => exact ⟨Or.imp t.1 s.1, And.imp t.2 s.2⟩

theorem commute (v : Table N) (p : Formula A N) :
    read facts (reflect v) p = dual (read facts v p) := by
  induction p with
  | fact a =>
    cases h : facts a <;> apply equal <;> simp [read, h, pos, neg, dual]
  | truth _ => rfl
  | flip _ t => rw [read, read, t]; rfl
  | both _ _ t s => rw [read, read, t, s, dual_meet]
  | either _ _ t s => rw [read, read, t, s, dual_join]

def step (v : Table N) : Table N := fun i => read facts v (d i)
def Fixed (v : Table N) := ∀ i, step facts d v i = v i
def LP (v : Table N) := Fixed facts d v ∧ ∀ i, Complete (v i)
def K3 (v : Table N) := Fixed facts d v ∧ ∀ i, Consistent (v i)

/-- Replace each occurrence of a truth atom with the expression named there.
    The replacement is simultaneous and goes one layer into the graph. -/
def expand : Formula A N → Formula A N
  | .fact a => .fact a
  | .truth i => d i
  | .flip p => .flip (expand p)
  | .both p q => .both (expand p) (expand q)
  | .either p q => .either (expand p) (expand q)

theorem transparent {v : Table N} (h : Fixed facts d v) (p : Formula A N) :
    read facts v (expand d p) = read facts v p := by
  induction p with
  | fact _ => rfl
  | truth i => exact h i
  | flip _ t => rw [expand, read, read, t]
  | both _ _ t s => rw [expand, read, read, t, s]
  | either _ _ t s => rw [expand, read, read, t, s]

theorem expand_iff (v : Table N) :
    Fixed facts d v ↔ ∀ p, read facts v (expand d p) = read facts v p :=
  ⟨transparent facts d, fun h i => h (.truth i)⟩

theorem complete_form {v : Table N} (h : ∀ i, Complete (v i)) (p : Formula A N) :
    Complete (read facts v p) := by
  induction p with
  | fact a => cases hn : facts a <;> simp [Complete, read, hn, pos, neg]
  | truth i => exact h i
  | flip _ t => exact Or.symm t
  | both _ _ t s =>
    rcases t with t | t
    · exact s.elim (fun b => .inl ⟨t, b⟩) (fun b => .inr (.inr b))
    · exact .inr (.inl t)
  | either _ _ t s =>
    rcases t with t | t
    · exact .inl (.inl t)
    · exact s.elim (fun b => .inl (.inr b)) (fun b => .inr ⟨t, b⟩)

theorem consistent_form {v : Table N} (h : ∀ i, Consistent (v i)) (p : Formula A N) :
    Consistent (read facts v p) := by
  induction p with
  | fact a => cases hn : facts a <;> simp [Consistent, read, hn, pos, neg]
  | truth i => exact h i
  | flip _ t => exact fun x => t ⟨x.2, x.1⟩
  | both _ _ t s =>
    exact fun x => x.2.elim (fun h => t ⟨x.1.1, h⟩) (fun h => s ⟨x.1.2, h⟩)
  | either _ _ t s =>
    exact fun x => x.1.elim (fun h => t ⟨h, x.2.1⟩) (fun h => s ⟨h, x.2.2⟩)

/-! The intersection of all pre-fixed tables is fixed. Reflection in
    the information order then supplies the greatest fixed table. -/
def lo : Table N := fun i =>
  ⟨∀ v, Less (step facts d v) v → (v i).yes,
   ∀ v, Less (step facts d v) v → (v i).no⟩

def hi := reflect (lo facts d)

theorem lower {v : Table N} (h : Less (step facts d v) v) : Less (lo facts d) v :=
  fun _ => ⟨fun l => l v h, fun l => l v h⟩

theorem lo_fixed : Fixed facts d (lo facts d) := by
  have pre : Less (step facts d (lo facts d)) (lo facts d) := by
    intro i
    have each (v : Table N) (hv : Less (step facts d v) v) :=
      between (monotone facts (lower facts d hv) (d i)) (hv i)
    exact ⟨fun hx v h => (each v h).1 hx, fun hx v h => (each v h).2 hx⟩
  have below : Less (lo facts d) (step facts d (lo facts d)) :=
    lower facts d (fun i => monotone facts pre (d i))
  exact fun i => coincide (pre i) (below i)

theorem reflect_fixed {v : Table N} (h : Fixed facts d v) : Fixed facts d (reflect v) :=
  fun i => (commute facts v (d i)).trans (congrArg dual (h i))

theorem extremal {v : Table N} (h : Fixed facts d v) :
    Less (lo facts d) v ∧ Less v (hi facts d) := by
  have first (u : Table N) (hu : Fixed facts d u) : Less (lo facts d) u :=
    lower facts d (fun i => by rw [hu i]; exact ⟨id, id⟩)
  refine ⟨first v h, ?_⟩
  intro i
  have h' : Below (dual (dual (v i))) (hi facts d i) :=
    reverse (first _ (reflect_fixed facts d h) i)
  rwa [twice] at h'

theorem existence : K3 facts d (lo facts d) ∧ LP facts d (hi facts d) := by
  have fixed := lo_fixed facts d
  have noClash (i : N) : Consistent (lo facts d i) :=
    fun h => ((extremal facts d fixed).2 i).1 h.1 h.2
  refine ⟨⟨fixed, noClash⟩, reflect_fixed facts d fixed, ?_⟩
  intro i
  exact (Classical.em (lo facts d i).yes).elim
    (fun yes => .inl (fun no => noClash i ⟨yes, no⟩)) .inr

/-- A sentence has a determinate least value exactly when every fixed
    table agrees on it, including fixed tables allowing gaps and gluts. -/
theorem settled (p : Formula A N) :
    Complete (read facts (lo facts d) p) ↔
      ∀ v, Fixed facts d v → read facts v p = read facts (lo facts d) p := by
  have opp : read facts (hi facts d) p = dual (read facts (lo facts d) p) :=
    commute facts _ p
  constructor
  · intro h v hv
    obtain ⟨low, high⟩ := extremal facts d hv
    have top := monotone facts high p
    rw [opp] at top
    apply coincide _ (monotone facts low p)
    rcases h with t | n
    · exact ⟨fun _ => t, fun hy => False.elim (top.2 hy t)⟩
    · exact ⟨fun hy => False.elim (top.1 hy n), fun _ => n⟩
  · intro h
    rw [← h (hi facts d) (existence facts d).2.1]
    exact complete_form facts (existence facts d).2.2 p

/-! No value equation for the Liar is postulated. A condition on the
    syntax assigned to its name makes such an equation follow. -/
theorem liar_law {v : Table N} {i : N} (hv : Fixed facts d v)
    (h : d i = .flip (.truth i)) : (v i).yes ↔ (v i).no := by
  have e := hv i
  unfold step at e
  rw [h] at e
  exact Iff.of_eq (congrArg Value.no e)

theorem glut_of_loop {x : Value} (t : Complete x) (loop : x.yes ↔ x.no) :
    x = glut := by
  have y := t.elim id loop.mpr
  exact equal ⟨fun _ => trivial, fun _ => y⟩ ⟨fun _ => trivial, fun _ => loop.mp y⟩

theorem liar_lp {v : Table N} {i : N} (hv : LP facts d v)
    (h : d i = .flip (.truth i)) : v i = glut :=
  glut_of_loop (hv.2 i) (liar_law facts d hv.1 h)

theorem liar_k3 {v : Table N} {i : N} (hv : K3 facts d v)
    (h : d i = .flip (.truth i)) : v i = gap := by
  have l := liar_law facts d hv.1 h
  exact equal ⟨fun y => hv.2 i ⟨y, l.mp y⟩, False.elim⟩
    ⟨fun n => hv.2 i ⟨l.mpr n, n⟩, False.elim⟩

theorem no_bivalence {i : N} (h : d i = .flip (.truth i)) :
    ¬ ∃ v, LP facts d v ∧ K3 facts d v := by
  rintro ⟨v, lp, k⟩
  have c := k.2 i
  rw [liar_lp facts d lp h] at c
  exact c ⟨trivial, trivial⟩

/-- A single table accepts the contradiction and rejects every false base fact.
    Here 'rejects' means absence of positive support. -/
theorem non_explosion {i : N} (h : d i = .flip (.truth i)) :
    ∃ v, LP facts d v ∧
      (read facts v (.both (.truth i) (.flip (.truth i)))).yes ∧
      ∀ a, facts a = false → ¬ (read facts v (.fact a)).yes := by
  obtain ⟨_, lp⟩ := existence facts d
  refine ⟨_, lp, ?_, ?_⟩
  · change (hi facts d i).yes ∧ (hi facts d i).no
    rw [liar_lp facts d lp h]
    exact ⟨trivial, trivial⟩
  · intro a ha
    simp [read, ha, neg]

/-- Material implication is definable using negation and disjunction.
    A Curry sentence targeting a false base fact refutes detachment. -/
theorem material_failure {i : N} {a : A} (h : d i = mat (.truth i) (.fact a))
    (ha : facts a = false) {v : Table N} (hv : LP facts d v) :
    (v i = glut) ∧ (read facts v (.truth i)).yes ∧
      (read facts v (mat (.truth i) (.fact a))).yes ∧ ¬ (read facts v (.fact a)).yes := by
  have e := hv.1 i
  unfold step at e
  rw [h] at e
  have loop : (v i).yes ↔ (v i).no := by
    have t := congrArg Value.yes e
    simp [mat, read, ha, join, neg, inv] at t
    exact t.symm
  have g := glut_of_loop (hv.2 i) loop
  rw [e]
  exact ⟨g, by rw [read, g]; trivial, by rw [g]; trivial, by simp [read, ha, neg]⟩

/-! Syntactic stress test. Reusable list assumptions permit contraction.
    Only the last rule depends on the switch. -/
inductive Deriv (defs : Graph A N) (strong : Bool) :
    List (Formula A N) → Formula A N → Prop where
  | hyp {Γ p} (m : p ∈ Γ) : Deriv defs strong Γ p
  | pack {Γ i} : Deriv defs strong Γ (defs i) → Deriv defs strong Γ (.truth i)
  | unpack {Γ i} : Deriv defs strong Γ (.truth i) → Deriv defs strong Γ (defs i)
  | pair {Γ p q} : Deriv defs strong Γ p → Deriv defs strong Γ q →
      Deriv defs strong Γ (.both p q)
  | left {Γ p q} : Deriv defs strong Γ (.both p q) → Deriv defs strong Γ p
  | right {Γ p q} : Deriv defs strong Γ (.both p q) → Deriv defs strong Γ q
  | introMat {Γ p q} : Deriv defs strong (p :: Γ) q → Deriv defs strong Γ (mat p q)
  | detach {Γ p q} : strong = true → Deriv defs strong Γ p →
      Deriv defs strong Γ (mat p q) → Deriv defs strong Γ q

theorem sound_without_detach {v : Table N} (hv : LP facts d v)
    {Γ : List (Formula A N)} {p : Formula A N} (t : Deriv d false Γ p)
    (hs : ∀ q ∈ Γ, (read facts v q).yes) : (read facts v p).yes := by
  induction t with
  | hyp h => exact hs _ h
  | @pack Γ i _ ih =>
    rw [read, ← hv.1 i]
    exact ih hs
  | @unpack Γ i _ ih =>
    change (step facts d v i).yes
    rw [hv.1 i]
    exact ih hs
  | pair _ _ ip iq => exact ⟨ip hs, iq hs⟩
  | left _ ih => exact (ih hs).1
  | right _ ih => exact (ih hs).2
  | @introMat Γ p q _ ih =>
    rcases complete_form facts hv.2 p with y | n
    · right
      apply ih
      intro r hr
      rcases List.mem_cons.mp hr with hr | hr
      · exact hr.symm ▸ y
      · exact hs r hr
    · exact .inl n
  | detach h _ _ _ _ => cases h

theorem curry {i : N} {q : Formula A N} (h : d i = mat (.truth i) q) :
    Deriv d true [] q := by
  have start : Deriv d true [.truth i] (.truth i) :=
    .hyp (List.mem_cons_self ..)
  have step := Deriv.unpack start
  rw [h] at step
  have conditional : Deriv d true [] (mat (.truth i) q) :=
    .introMat (.detach rfl start step)
  have base : Deriv d true [] (.truth i) := .pack (h.symm ▸ conditional)
  exact .detach rfl base conditional

/-! One explicit name for the Liar, plus a name for each possible
    Curry target. The target syntax can itself refer to arbitrary names.
    No arithmetic coding or diagonal lemma is assumed here. -/
inductive Code (A : Type) where
  | liar
  | atom (a : A)
  | quote (i : Code A)
  | flip (i : Code A)
  | both (i j : Code A)
  | either (i j : Code A)

def encode : Formula A (Code A) → Code A
  | .fact a => .atom a
  | .truth i => .quote i
  | .flip p => .flip (encode p)
  | .both p q => .both (encode p) (encode q)
  | .either p q => .either (encode p) (encode q)

def decode : Code A → Formula A (Code A)
  | .liar => .truth .liar
  | .atom a => .fact a
  | .quote i => .truth i
  | .flip i => .flip (decode i)
  | .both i j => .both (decode i) (decode j)
  | .either i j => .either (decode i) (decode j)

theorem inverse (p : Formula A (Code A)) : decode (encode p) = p := by
  induction p <;> simp_all [decode, encode]

def rich (i : Code A) : Formula A (Code A) :=
  match i with
  | .liar => .flip (.truth .liar)
  | _ => mat (.truth i) (decode i)

theorem diagonal (p : Formula A (Code A)) :
    rich (encode p) = mat (.truth (encode p)) p := by
  have e : rich (encode p) = mat (.truth (encode p)) (decode (encode p)) := by
    cases p <;> rfl
  rw [inverse] at e
  exact e

/-- In the same language, an LP model with a Liar and an undesignated
    sentence, a sound weak calculus, and a strengthened trivial calculus. -/
theorem divide :
    (∃ v, LP id rich v ∧ v .liar = glut ∧ ¬ (read id v (.fact false)).yes) ∧
    ¬ Deriv (rich (A := Bool)) false [] (.fact false) ∧
    ∀ p : Formula Bool (Code Bool), Deriv rich true [] p := by
  have hv := (existence (id : Bool → Bool) rich).2
  have f : ¬ (read id (hi id rich) (.fact false)).yes := by simp [read, neg]
  refine ⟨⟨_, hv, liar_lp id rich hv rfl, f⟩, ?_, fun p => curry rich (diagonal p)⟩
  exact fun t => f (sound_without_detach id rich hv t (by simp))

theorem four_valued_liar {i : N} (h : d i = .flip (.truth i)) (x : Value) :
    (∃ v, Fixed facts d v ∧ v i = x) ↔ x = gap ∨ x = glut := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases y : (v i).yes
    · exact .inr (glut_of_loop (.inl y) (liar_law facts d hv h))
    · exact .inl (equal ⟨y, False.elim⟩
        ⟨fun n => y ((liar_law facts d hv h).mpr n), False.elim⟩)
  · obtain ⟨k, lp⟩ := existence facts d
    rintro (rfl | rfl)
    · exact ⟨_, k.1, liar_k3 facts d k h⟩
    · exact ⟨_, lp.1, liar_lp facts d lp h⟩

/-- Self-reference without a negation admits each LP value, even
    alongside a Liar. The greatest solution is only one selection. -/
def dialogue : Graph Bool Bool
  | true => .flip (.truth true)
  | false => .truth false

theorem truth_teller (x : Value) (hx : Complete x) :
    ∃ v, LP id dialogue v ∧ v true = glut ∧ v false = x := by
  refine ⟨fun b => if b then glut else x, ⟨?_, ?_⟩, rfl, rfl⟩
  · intro b
    cases b <;> rfl
  · intro b
    cases b
    · exact hx
    · exact .inl trivial

/-- The strengthened challenge. A connective that reports exactly the
    absence of positive support cannot be added with unrestricted recursion. -/
theorem revenge (operator : Value → Value)
    (accurate : ∀ x, (operator x).yes ↔ ¬x.yes) : ¬ ∃ x, x = operator x := by
  rintro ⟨x, eq⟩
  have loop := (Iff.of_eq (congrArg Value.yes eq)).trans (accurate x)
  have n : ¬x.yes := fun y => loop.mp y y
  exact n (loop.mpr n)

/-- Even requiring just positive support when truth is absent eliminates
    the gap at the Liar, if the connective is the existing negation. -/
theorem extra_demand {i : N} (h : d i = .flip (.truth i)) {v : Table N}
    (hv : Fixed facts d v) :
    ((¬ (v i).yes) → (inv (v i)).yes) ↔ v i = glut := by
  constructor
  · intro req
    apply glut_of_loop _ (liar_law facts d hv h)
    exact (Classical.em (v i).yes).elim .inl (fun n => .inr (req n))
  · intro eq
    rw [eq]
    exact fun _ => trivial

/-! A direct test of Priest's two routes in §6.2. D can mean theoremhood
or designation. The conditional is now arbitrary. Both directions of the
Curry equivalence must be available in the object language. -/

variable {V : Type} {D : V → Prop} {arr conj : V → V → V}

def Detaches (D : V → Prop) (arr : V → V → V) :=
  ∀ x y, D x → D (arr x y) → D y

def Absorbs (D : V → Prop) (arr : V → V → V) :=
  ∀ x y, D (arr x (arr x y)) → D (arr x y)

def Asserts (D : V → Prop) (arr conj : V → V → V) :=
  ∀ x y, D (arr (conj x (arr x y)) y)

def BothWays (D : V → Prop) (arr : V → V → V) (x y : V) :=
  D (arr x y) ∧ D (arr y x)

def CurrySupply (D : V → Prop) (arr : V → V → V) :=
  ∀ q, ∃ c, BothWays D arr c (arr c q)

theorem by_absorption (mp : Detaches D arr) (absorb : Absorbs D arr)
    {c q : V} (pair : BothWays D arr c (arr c q)) : D q := by
  have cond := absorb c q pair.1
  have card := mp _ _ cond pair.2
  exact mp _ _ card cond

theorem absorption_trivial (mp : Detaches D arr) (absorb : Absorbs D arr)
    (supply : CurrySupply D arr) : ∀ q, D q := by
  intro q
  obtain ⟨_, pair⟩ := supply q
  exact by_absorption mp absorb pair

/-- Assertion is an object-language principle. The argument only needs
replacement inside one particular kind of context and contraction of
a repeated conjunct in the antecedent. -/
theorem by_assertion (mp : Detaches D arr) (assertion : Asserts D arr conj)
    (replace : ∀ x y z, BothWays D arr x y →
      D (arr (conj x y) z) → D (arr (conj x x) z))
    (repeatLeft : ∀ x z, D (arr (conj x x) z) → D (arr x z))
    {c q : V} (pair : BothWays D arr c (arr c q)) : D q := by
  have twice := replace _ _ q pair (assertion c q)
  have cond := repeatLeft c q twice
  exact mp _ _ (mp _ _ cond pair.2) cond

/-! A separate scale of rational degrees. Only 1 is designated. Using
all fractions in the unit interval allows a Curry value for every
target, including intermediate degrees. -/

abbrev Degree := {x : Rat // 0 ≤ x ∧ x ≤ 1}
def topOnly (x : Degree) : Prop := x.val = 1

def luk (x y : Degree) : Degree :=
  ⟨if x.val ≤ y.val then 1 else 1 - x.val + y.val, by
    obtain ⟨_, hi⟩ := x.property
    obtain ⟨lo, _⟩ := y.property
    split <;> grind⟩

def weakMeet (x y : Degree) : Degree := if x.val ≤ y.val then x else y
def curryDegree (q : Degree) : Degree :=
  ⟨(1 + q.val) / 2, by obtain ⟨lo, hi⟩ := q.property; grind⟩

theorem luk_top (x y : Degree) :
    topOnly (luk x y) ↔ x.val ≤ y.val := by
  unfold topOnly luk
  dsimp
  split <;> grind

theorem luk_laws :
    Detaches topOnly luk ∧
    (∀ x y, BothWays topOnly luk x y ↔ x = y) ∧
    ∀ x, weakMeet x x = x := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hxy
    have le := (luk_top x y).mp hxy
    unfold topOnly at hx
    rw [hx] at le
    exact Rat.le_antisymm y.property.2 le
  · intro x y
    rw [BothWays, luk_top, luk_top, Subtype.ext_iff]
    exact ⟨fun h => Rat.le_antisymm h.1 h.2, fun h => by rw [h]; grind⟩
  · intro x
    simp [weakMeet]

theorem luk_curry (c q : Degree) :
    BothWays topOnly luk c (luk c q) ↔ c = curryDegree q := by
  obtain ⟨_, chi⟩ := c.property
  obtain ⟨_, qhi⟩ := q.property
  rw [luk_laws.2.1, Subtype.ext_iff, Subtype.ext_iff]
  simp only [luk, curryDegree]
  split <;> grind

def lowDegree : Degree := ⟨0, by decide⟩
def halfDegree : Degree := ⟨1/2, by grind⟩

def three (x : Degree) := x.val = 0 ∨ x.val = 1/2 ∨ x.val = 1

/-- The three values already suffice to refute both rules locally.
The target 1/2 exposes the missing Curry pair on that small scale. -/
theorem three_values :
    (∀ x y, three x → three y → three (luk x y) ∧ three (weakMeet x y)) ∧
    BothWays topOnly luk halfDegree (luk halfDegree lowDegree) ∧
    ¬ topOnly (luk halfDegree lowDegree) ∧
    ¬ topOnly (luk (weakMeet halfDegree (luk halfDegree lowDegree)) lowDegree) ∧
    ¬ ∃ c, three c ∧ BothWays topOnly luk c (luk c halfDegree) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    unfold three luk weakMeet at *
    split <;> grind
  · rw [luk_curry, Subtype.ext_iff]
    simp only [halfDegree, curryDegree, lowDegree]
    grind
  · rw [luk_top]
    simp only [halfDegree, lowDegree]
    grind
  · rw [luk_top]
    simp only [weakMeet, luk, halfDegree, lowDegree]
    grind
  · rintro ⟨c, onScale, eq⟩
    rw [(luk_curry _ _).mp eq] at onScale
    simp only [three, curryDegree, halfDegree] at onScale
    grind

/-- The failure of absorption does not rely on running out of Curry
values. Even universal supply and detachment together leave 0 out. -/
theorem luk_countermodel :
    Detaches topOnly luk ∧ CurrySupply topOnly luk ∧ ¬ topOnly lowDegree ∧
    ¬ Absorbs topOnly luk ∧ ¬ Asserts topOnly luk weakMeet := by
  have supply : CurrySupply topOnly luk :=
    fun q => ⟨curryDegree q, (luk_curry _ _).mpr rfl⟩
  have fails : ¬ topOnly lowDegree := by unfold topOnly; decide
  refine ⟨luk_laws.1, supply, fails, ?_, ?_⟩
  · exact fun law => fails (absorption_trivial luk_laws.1 law supply lowDegree)
  · intro law
    apply fails
    obtain ⟨c, pair⟩ := supply lowDegree
    apply by_assertion luk_laws.1 law _ _ pair
    · intro x y z eq
      rw [(luk_laws.2.1 x y).mp eq]
      exact id
    · intro x z
      rw [luk_laws.2.2 x]
      exact id

/-! Return to the material syntax to see which hypothesis fails. -/

/-- Folding, unfolding and conditional proof supply both Curry
directions even in the calculus without detachment. -/
theorem material_pairs (strong : Bool) :
    CurrySupply (Deriv (rich (A := A)) strong []) mat := by
  intro q
  let c : Formula A (Code A) := .truth (encode q)
  have eq : rich (encode q) = mat c q := diagonal q
  refine ⟨c, ?_, ?_⟩
  · apply Deriv.introMat
    rw [← eq]
    exact Deriv.unpack (.hyp (List.mem_cons_self ..))
  · apply Deriv.introMat
    apply Deriv.pack
    rw [eq]
    exact .hyp (List.mem_cons_self ..)

/-- In the rich LP network, material implication retains absorption
and the Curry pairs. Detachment fails at every LP solution. -/
theorem material_control {v : Table (Code Bool)} (hv : LP id rich v) :
    let D := fun p => (read id v p).yes
    Absorbs D mat ∧ CurrySupply D mat ∧ ¬ D (.fact false) ∧ ¬ Detaches D mat := by
  let D := fun p => (read id v p).yes
  have absorb : Absorbs D mat := by
    intro x y premise
    change (read id v x).no ∨ (read id v x).no ∨ (read id v y).yes at premise
    exact premise.elim Or.inl id
  have supply : CurrySupply D mat := by
    intro q
    obtain ⟨c, h, k⟩ := material_pairs false q
    exact ⟨c, sound_without_detach id rich hv h (by simp),
      sound_without_detach id rich hv k (by simp)⟩
  have rejected : ¬ D (.fact false) := by simp [D, read, neg]
  exact ⟨absorb, supply, rejected, fun mp =>
    rejected (absorption_trivial mp absorb supply (.fact false))⟩

/-! Priest's overlap predicate in The Logical Structure of Dialectic,
§§3–4. Return to the LP language. A test must identify exactly the
overlap and must be free of negative support there. -/

def Overlap (x : Value) : Prop := x.yes ∧ x.no
def Marks (x test : Value) : Prop :=
  (test.yes ↔ Overlap x) ∧ (Overlap x → ¬ test.no)

def marker (x : Value) : Value := ⟨Overlap x, ¬ Overlap x⟩

/-- Ordinary conjunction gets the positive extension exactly right.
At the very points in it, the conjunction has negative support too. -/
theorem ordinary_overlap (x : Value) :
    ((meet x (inv x)).yes ↔ Overlap x) ∧
    (Overlap x → meet x (inv x) = glut ∧ marker x = pos) := by
  refine ⟨Iff.rfl, fun h => ⟨?_, ?_⟩⟩
  · apply equal <;> simp [meet, inv, glut, h.1, h.2]
  · apply equal <;> simp [marker, pos, h]

theorem marker_value (x y : Value) :
    Complete y ∧ Marks x y ↔ y = marker x := by
  constructor
  · rintro ⟨covered, yes, clean⟩
    exact equal yes ⟨fun n h => clean h n,
      fun miss => covered.resolve_left (fun h => miss (yes.mp h))⟩
  · rintro rfl
    exact ⟨Classical.em _, Iff.rfl, fun h no => no h⟩

/-- If two assignments differ by added support, an old formula cannot
mark a newly appearing overlap. Its earlier negative support persists. -/
theorem marker_rigidity {v u : Table N} (grow : Less v u) (covered : ∀ i, Complete (v i))
    {p test : Formula A N} (before : Marks (read facts v p) (read facts v test))
    (after : Marks (read facts u p) (read facts u test)) :
    Overlap (read facts v p) ↔ Overlap (read facts u p) := by
  have rises := monotone facts grow p
  refine ⟨fun h => ⟨rises.1 h.1, rises.2 h.2⟩, ?_⟩
  intro both
  have no : ¬ (read facts v test).no :=
    fun h => after.2 both ((monotone facts grow test).2 h)
  exact before.1.mp ((complete_form facts covered test).resolve_right no)

/-- With a bivalent base fact available, one old formula marks p in
every LP solution exactly when the overlap verdict is constant across
solutions. Compare each solution with the greatest one. -/
theorem marker_iff (a : A) (p : Formula A N) :
    (∃ test, ∀ v, LP facts d v → Marks (read facts v p) (read facts v test)) ↔
    ∀ v u, LP facts d v → LP facts d u →
      (Overlap (read facts v p) ↔ Overlap (read facts u p)) := by
  have best := (existence facts d).2
  constructor
  · rintro ⟨test, marks⟩
    have compare (v) (hv : LP facts d v) :=
      marker_rigidity facts (extremal facts d hv.1).2 hv.2 (marks v hv) (marks _ best)
    exact fun v u hv hu => (compare v hv).trans (compare u hu).symm
  · intro same
    let taut : Formula A N := .either (.fact a) (.flip (.fact a))
    have value (v : Table N) : read facts v taut = pos := by
      cases b : facts a <;> apply equal <;> simp [taut, read, b, join, inv, pos, neg]
    by_cases hit : Overlap (read facts (hi facts d) p)
    · refine ⟨taut, fun v hv => ?_⟩
      rw [value]
      exact ⟨iff_of_true trivial ((same _ _ hv best).mpr hit), fun _ => id⟩
    · refine ⟨.flip taut, fun v hv => ?_⟩
      have absent := mt (same _ _ hv best).mp hit
      rw [read, value]
      exact ⟨iff_of_false id absent, fun h => False.elim (absent h)⟩

/-- One network suffices. The truth-teller can gain negative support,
whereas the Liar remains both true and false in every LP solution. -/
theorem marker_undefinable :
    ¬ ∃ test, ∀ v, LP id dialogue v → Marks (v false) (read id v test) := by
  intro h
  have same := (marker_iff id dialogue true (.truth false)).mp h
  obtain ⟨v, hv, _, single⟩ := truth_teller pos (.inl trivial)
  obtain ⟨u, hu, _, both⟩ := truth_teller glut (.inl trivial)
  have eq : Overlap (v false) ↔ Overlap (u false) := same v u hv hu
  rw [single, both] at eq
  exact (eq.mpr ⟨trivial, trivial⟩).2

/-! Add a fresh primitive to mark one old formula. Old definitions
cannot refer to the new name. This gives a one-way extension. -/
def old : Formula A N → Formula A (Option N)
  | .fact a => .fact a
  | .truth i => .truth (some i)
  | .flip p => .flip (old p)
  | .both p q => .both (old p) (old q)
  | .either p q => .either (old p) (old q)

def prior (u : Table (Option N)) : Table N := fun i => u (some i)

theorem old_reading (u : Table (Option N)) (p : Formula A N) :
    read facts u (old p) = read facts (prior u) p := by
  induction p <;> simp_all [old, read, prior]

def Augmented (p : Formula A N) (u : Table (Option N)) : Prop :=
  (∀ i, Complete (u i)) ∧
  (∀ i, read facts u (old (d i)) = u (some i)) ∧
  Marks (read facts u (old p)) (u none)

theorem augmented_iff (p : Formula A N) (u : Table (Option N)) :
    Augmented facts d p u ↔ LP facts d (prior u) ∧
      u none = marker (read facts (prior u) p) := by
  simp only [Augmented, old_reading]
  constructor
  · rintro ⟨covered, fixed, mark⟩
    exact ⟨⟨fixed, fun i => covered (some i)⟩, (marker_value _ _).mp ⟨covered none, mark⟩⟩
  · rintro ⟨hp, fresh⟩
    have check := (marker_value _ _).mpr fresh
    refine ⟨?_, hp.1, check.2⟩
    intro i
    cases i with
    | some j => exact hp.2 j
    | none => exact check.1

/-- Each LP solution has a unique extension with this marker. Every
old sentence keeps both of its supports, including any contradictions. -/
theorem fresh_extension (p : Formula A N) (v : Table N) :
    LP facts d v ↔ ∃ u, Augmented facts d p u ∧
      (∀ q, read facts u (old q) = read facts v q) ∧
      ∀ w, Augmented facts d p w → prior w = v → w = u := by
  constructor
  · intro hv
    let u : Table (Option N) := fun i =>
      match i with
      | some j => v j
      | none => marker (read facts v p)
    refine ⟨u, (augmented_iff _ _ _ _).mpr ⟨hv, rfl⟩, old_reading facts u, ?_⟩
    intro w hw eq
    funext i
    cases i with
    | some j => exact congrFun eq j
    | none =>
      have value := ((augmented_iff _ _ _ _).mp hw).2
      rw [eq] at value
      exact value
  · rintro ⟨u, hu, keeps, _⟩
    have eq : prior u = v := funext fun i => keeps (.truth i)
    rw [← eq]
    exact ((augmented_iff _ _ _ _).mp hu).1

/-- The old definitions could not refer to the new test. If they can,
try assigning X the conjunction of a Liar L and the denial of the
marker for X. These local equations have no LP solution. -/
theorem marker_revenge {l x test : Value} (liar : Overlap l)
    (covered : Complete test) (mark : Marks x test) :
    x ≠ meet l (inv test) := by
  intro eq
  have yes : x.yes ↔ l.yes ∧ test.no := Iff.of_eq (congrArg Value.yes eq)
  have no : x.no := (Iff.of_eq (congrArg Value.no eq)).mpr (.inl liar.2)
  have absent : ¬ Overlap x := fun h => mark.2 h (yes.mp h.1).2
  have negative := covered.resolve_left (fun h => absent (mark.1.mp h))
  exact absent ⟨yes.mpr ⟨liar.1, negative⟩, no⟩

end Reconstruction

end Philosophy.Arguments.Liar
end
