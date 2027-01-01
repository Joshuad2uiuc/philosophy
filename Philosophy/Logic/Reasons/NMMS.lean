module

public import Philosophy.Logic.Reasons.Space

/-!
# NMMS over finite two-sided contexts

Ulf Hlobil, ch. 3 in Hlobil and Brandom, *Reasons for Logic, Logic for
Reasons* (2025), pp. 109–115. `Derives` uses Ax1 and the eight introduction
rules. Finite sets implement exchange and contraction. The premises of
branching rules include the joint case, even with arbitrary side formulas.

We read ch. 5, Definitions 68, 70 and 75 and Theorem 76, through the
representatives in `Space`. The restriction to union-closed atomic families
is our own sufficient condition. The goodness predicate is arbitrary, so
the calculation works with or without further frame constraints. The
canonical model takes each atomic occurrence to one singleton candidate.
-/

@[expose] public section
namespace Philosophy.Logic.Reasons

open Signed Family

inductive Formula (α : Type*) where
  | atom (a : α)
  | neg (a : Formula α)
  | imp (a b : Formula α)
  | conj (a b : Formula α)
  | disj (a b : Formula α)
  deriving DecidableEq

open Formula

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def literal : Signed α → Signed (Formula α)
  | left a => left (atom a)
  | right a => right (atom a)

/-- Include a base sequent in the larger language. -/
def liftBase (s : Sequent α) : Sequent (Formula α) := s.image literal

inductive Derives (I : Base α) : Sequent (Formula α) → Prop where
  | base {s} : I s → Derives I (liftBase s)
  | negL {s a} : Derives I (insert (right a) s) → Derives I (insert (left (neg a)) s)
  | negR {s a} : Derives I (insert (left a) s) → Derives I (insert (right (neg a)) s)
  | impL {s a b} :
      Derives I (insert (right a) s) → Derives I (insert (left b) s) →
      Derives I (insert (right a) (insert (left b) s)) →
      Derives I (insert (left (imp a b)) s)
  | impR {s a b} : Derives I (insert (left a) (insert (right b) s)) →
      Derives I (insert (right (imp a b)) s)
  | conjL {s a b} : Derives I (insert (left a) (insert (left b) s)) →
      Derives I (insert (left (conj a b)) s)
  | conjR {s a b} :
      Derives I (insert (right a) s) → Derives I (insert (right b) s) →
      Derives I (insert (right a) (insert (right b) s)) →
      Derives I (insert (right (conj a b)) s)
  | disjL {s a b} :
      Derives I (insert (left a) s) → Derives I (insert (left b) s) →
      Derives I (insert (left a) (insert (left b) s)) →
      Derives I (insert (left (disj a b)) s)
  | disjR {s a b} : Derives I (insert (right a) (insert (right b) s)) →
      Derives I (insert (right (disj a b)) s)

/-- A premise role and a conclusion role. -/
structure Content (β : Type*) [DecidableEq β] where
  premise : Family β
  conclusion : Family β

/-- The four connective clauses from Definition 70, on representatives. -/
def interpret (v : α → Content β) : Formula α → Content β
  | atom a => v a
  | neg a => ⟨(interpret v a).conclusion, (interpret v a).premise⟩
  | imp a b =>
      ⟨branch (interpret v a).conclusion (interpret v b).premise,
       join (interpret v a).premise (interpret v b).conclusion⟩
  | conj a b =>
      ⟨join (interpret v a).premise (interpret v b).premise,
       branch (interpret v a).conclusion (interpret v b).conclusion⟩
  | disj a b =>
      ⟨branch (interpret v a).premise (interpret v b).premise,
       join (interpret v a).conclusion (interpret v b).conclusion⟩

def side (v : α → Content β) : Signed (Formula α) → Family β
  | left a => (interpret v a).premise
  | right a => (interpret v a).conclusion

/-- Adjoin all the relevant roles. The empty sequent gives one empty candidate. -/
def expand (v : α → Content β) (s : Sequent (Formula α)) : Family β :=
  s.fold join (single ∅) (side v)

theorem expand_insert (v : α → Content β) (a : Signed (Formula α)) (s : Sequent (Formula α)) :
    expand v (insert a s) = join (side v a) (expand v s) :=
  Finset.fold_insert_idem

def canonical (a : α) : Content α := ⟨single {left a}, single {right a}⟩

theorem expand_base (s : Sequent α) : expand canonical (liftBase s) = single s := by
  induction s using Finset.induction_on with
  | empty => simp [liftBase, expand]
  | insert a s _ ih =>
    have he : side canonical (literal a) = single {a} := by cases a <;> rfl
    unfold liftBase at *
    rw [Finset.image_insert, expand_insert, ih, he, join_single, Finset.singleton_union]

/-- Entailment in a single interpretation. See `all_representatives_iff`. -/
def Holds (J : Base β) (v : α → Content β) (s : Sequent (Formula α)) : Prop :=
  ∀ t ∈ (expand v s).members, J t

/-- Fitness only asks that the atomic implications in the base be honored. -/
def Fit (I : Base α) (J : Base β) (v : α → Content β) : Prop :=
  ∀ s, I s → Holds J v (liftBase s)

theorem canonical_holds (I : Base α) (s : Sequent α) :
    Holds I canonical (liftBase s) ↔ I s := by
  simp [Holds, expand_base, single]

theorem canonical_fit (I : Base α) : Fit I I canonical :=
  fun s => (canonical_holds I s).mpr

theorem branch_iff (X Y Z : Family β) (J : Base β) :
    (∀ t ∈ (join (branch X Y) Z).members, J t) ↔
      (∀ t ∈ (join X Z).members, J t) ∧
      (∀ t ∈ (join Y Z).members, J t) ∧
      (∀ t ∈ (join X (join Y Z)).members, J t) := by
  rw [← join_assoc]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rintro _ ⟨x, hx, z, hz, rfl⟩
    · exact h _ ⟨x, .inl hx, z, hz, rfl⟩
    · exact h _ ⟨x, .inr (.inl hx), z, hz, rfl⟩
    · exact h _ ⟨x, .inr (.inr hx), z, hz, rfl⟩
  · rintro ⟨u, v, w⟩ _ ⟨x, (hx | hx | hx), z, hz, rfl⟩
    · exact u _ ⟨x, hx, z, hz, rfl⟩
    · exact v _ ⟨x, hx, z, hz, rfl⟩
    · exact w _ ⟨x, hx, z, hz, rfl⟩

variable {I : Base α} {J : Base β} {v : α → Content β} {s : Sequent (Formula α)}

/-- Induction on the proof tree allows arbitrary fit interpretations. -/
theorem sound (fit : Fit I J v) (h : Derives I s) : Holds J v s := by
  induction h with
  | base h => exact fit _ h
  | negL _ h | negR _ h | impR _ h | conjL _ h | disjR _ h =>
    simpa only [Holds, expand_insert, side, interpret, join_assoc] using h
  | impL _ _ _ a b c | conjR _ _ _ a b c | disjL _ _ _ a b c =>
    simpa only [Holds, expand_insert, side, interpret, branch_iff] using And.intro a (And.intro b c)

/- Completeness reconstructs proofs in any surrounding context, using the
   atomic leaves of the canonical expansion. This argument is our own. -/
private def Realizes (I : Base α) (a : Signed (Formula α)) (X : Family α) : Prop :=
  ∀ s, (∀ t ∈ X.members, Derives I (liftBase t ∪ s)) → Derives I (insert a s)

private theorem realize_pair {a b : Signed (Formula α)} {X Y : Family α}
    (ha : Realizes I a X) (hb : Realizes I b Y)
    (h : ∀ t ∈ (join X Y).members, Derives I (liftBase t ∪ s)) :
    Derives I (insert a (insert b s)) := by
  apply ha
  intro x hx
  rw [Finset.union_insert]
  apply hb
  intro y hy
  have k := h _ ⟨x, hx, y, hy, rfl⟩
  unfold liftBase at *
  rw [Finset.image_union, Finset.union_assoc, Finset.union_left_comm] at k
  exact k

private theorem realize_join {a b c : Signed (Formula α)} {X Y : Family α}
    (ha : Realizes I a X) (hb : Realizes I b Y)
    (rule : ∀ {t}, Derives I (insert a (insert b t)) → Derives I (insert c t)) :
    Realizes I c (join X Y) :=
  fun _ h => rule (realize_pair ha hb h)

private theorem realize_branch {a b c : Signed (Formula α)} {X Y : Family α}
    (ha : Realizes I a X) (hb : Realizes I b Y)
    (rule : ∀ {t}, Derives I (insert a t) → Derives I (insert b t) →
      Derives I (insert a (insert b t)) → Derives I (insert c t)) :
    Realizes I c (branch X Y) := by
  intro t h
  exact rule (ha t fun x hx => h x (.inl hx)) (hb t fun y hy => h y (.inr (.inl hy)))
    (realize_pair ha hb fun z hz => h z (.inr (.inr hz)))

private theorem realize_formula (a : Formula α) :
    Realizes I (left a) (interpret canonical a).premise ∧
    Realizes I (right a) (interpret canonical a).conclusion := by
  induction a with
  | atom p =>
    constructor <;> intro s h
    · simpa [liftBase, literal] using h {left p} rfl
    · simpa [liftBase, literal] using h {right p} rfl
  | neg a h => exact ⟨fun t k => .negL (h.2 t k), fun t k => .negR (h.1 t k)⟩
  | imp a b h k =>
    exact ⟨realize_branch h.2 k.1 .impL, realize_join h.1 k.2 .impR⟩
  | conj a b h k =>
    exact ⟨realize_join h.1 k.1 .conjL, realize_branch h.2 k.2 .conjR⟩
  | disj a b h k =>
    exact ⟨realize_branch h.1 k.1 .disjL, realize_join h.2 k.2 .disjR⟩

private theorem reassemble (s t : Sequent (Formula α))
    (h : ∀ u ∈ (expand canonical s).members, Derives I (liftBase u ∪ t)) :
    Derives I (s ∪ t) := by
  induction s using Finset.induction_on generalizing t with
  | empty => simpa [liftBase] using h ∅ rfl
  | insert a s _ ih =>
    have step : Realizes I a (side canonical a) := by
      cases a with
      | left p => exact (realize_formula p).1
      | right p => exact (realize_formula p).2
    rw [Finset.insert_union]
    apply step
    intro x hx
    rw [expand_insert] at h
    rw [Finset.union_left_comm]
    apply ih
    intro y hy
    have k := h _ ⟨x, hx, y, hy, rfl⟩
    unfold liftBase at *
    rw [Finset.image_union, Finset.union_assoc, Finset.union_left_comm] at k
    exact k

/-- The atomic leaves obtained compositionally suffice to reconstruct a proof. -/
theorem complete (h : Holds I canonical s) : Derives I s := by
  have proof := reassemble (I := I) s ∅ fun u hu => by
    rw [Finset.union_empty]
    exact .base (h u hu)
  simpa using proof

/-- Exact reduction of finite NMMS derivability to the original base. -/
theorem derives_iff : Derives I s ↔ ∀ t ∈ (expand canonical s).members, I t :=
  ⟨sound (canonical_fit I), complete⟩

/-- Finite fit-model theorem with union-closed representatives. The quantifier
over bearer types includes the canonical interpretation on the base itself. -/
theorem fit_iff {A : Type} [DecidableEq A] (R : Base A) (t : Sequent (Formula A)) :
    Derives R t ↔ ∀ (B : Type) [DecidableEq B] (K : Base B) (w : A → Content B),
      Fit R K w → Holds K w t :=
  ⟨fun d _ _ _ _ fit => sound fit d, fun h => complete (h A R canonical (canonical_fit R))⟩

/-- Fact 3, with no requirement of monotonicity, Cut or even Containment. -/
theorem conservative (I : Base α) (t : Sequent α) : Derives I (liftBase t) ↔ I t :=
  derives_iff.trans (canonical_holds I t)

variable {a b : Formula α}

theorem neg_left_iff :
    Derives I (insert (left (neg a)) s) ↔ Derives I (insert (right a) s) := by
  simp only [derives_iff, expand_insert, side, interpret]

theorem neg_right_iff :
    Derives I (insert (right (neg a)) s) ↔ Derives I (insert (left a) s) := by
  simp only [derives_iff, expand_insert, side, interpret]

theorem imp_left_iff :
    Derives I (insert (left (imp a b)) s) ↔
      Derives I (insert (right a) s) ∧ Derives I (insert (left b) s) ∧
      Derives I (insert (right a) (insert (left b) s)) := by
  simp only [derives_iff, expand_insert, side, interpret, branch_iff]

theorem imp_right_iff :
    Derives I (insert (right (imp a b)) s) ↔
      Derives I (insert (left a) (insert (right b) s)) := by
  simp only [derives_iff, expand_insert, side, interpret, join_assoc]

theorem conj_left_iff :
    Derives I (insert (left (conj a b)) s) ↔
      Derives I (insert (left a) (insert (left b) s)) := by
  simp only [derives_iff, expand_insert, side, interpret, join_assoc]

theorem conj_right_iff :
    Derives I (insert (right (conj a b)) s) ↔
      Derives I (insert (right a) s) ∧ Derives I (insert (right b) s) ∧
      Derives I (insert (right a) (insert (right b) s)) := by
  simp only [derives_iff, expand_insert, side, interpret, branch_iff]

theorem disj_left_iff :
    Derives I (insert (left (disj a b)) s) ↔
      Derives I (insert (left a) s) ∧ Derives I (insert (left b) s) ∧
      Derives I (insert (left a) (insert (left b) s)) := by
  simp only [derives_iff, expand_insert, side, interpret, branch_iff]

theorem disj_right_iff :
    Derives I (insert (right (disj a b)) s) ↔
      Derives I (insert (right a) (insert (right b) s)) := by
  simp only [derives_iff, expand_insert, side, interpret, join_assoc]

/-- The tree on p. 110 in both directions. All three leaves are tested. -/
theorem tree_iff (I : Base α) (p r s q : α) :
    Derives I {right (imp (disj (conj (atom p) (atom r)) (atom s)) (atom q))} ↔
      I {left p, left r, right q} ∧ I {left s, right q} ∧
      I {left p, left r, left s, right q} := by
  refine (imp_right_iff (s := ∅)).trans ?_
  rw [disj_left_iff, conj_left_iff, conj_left_iff]
  simpa [liftBase, literal] using
    (and_congr (conservative I {left p, left r, right q})
      (and_congr (conservative I {left s, right q})
        (conservative I {left p, left r, left s, right q})))

end Philosophy.Logic.Reasons
end
