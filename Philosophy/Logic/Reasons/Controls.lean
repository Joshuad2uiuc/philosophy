module

public import Philosophy.Logic.Reasons.NMMS

/-!
# Structural tests and a limit of the representation

The nine atoms and five special implications in `Toy` come from Ulf Hlobil,
ch. 3, pp. 118–119 of Hlobil and Brandom (2025). The two-bearer controls
are our own. They isolate the third premise on p. 109 and a restriction in
our reading of the implication-space clauses in ch. 5.
-/

@[expose] public section
namespace Philosophy.Logic.Reasons

open Signed Formula

variable {α : Type*}

def swapSide : Signed α → Signed α
  | left a => right a
  | right a => left a

def Overlap (s : Sequent α) : Prop := ∃ a ∈ s, swapSide a ∈ s

theorem overlap_iff (s : Sequent α) :
    Overlap s ↔ ∃ a, left a ∈ s ∧ right a ∈ s := by
  constructor
  · rintro ⟨(a | a), h, k⟩
    · exact ⟨a, h, k⟩
    · exact ⟨a, k, h⟩
  · rintro ⟨a, h, k⟩
    exact ⟨left a, h, k⟩

def Containment (I : Base α) : Prop := ∀ s, Overlap s → I s

variable [DecidableEq α]

def Weakening (I : Base α) : Prop := ∀ s t, I s → I (s ∪ t)

def MixedCut (I : Base α) : Prop :=
  ∀ s t a, I (insert (right a) s) → I (insert (left a) t) → I (s ∪ t)

namespace Toy

inductive Atom where
  | p | q | r | s | t | u | v | w | x
  deriving DecidableEq

open Atom

def base : Base Atom := fun c =>
  Overlap c ∨ c = {left p, right q} ∨ c = {left s, left t} ∨
    c = {left p, left q, right v} ∨ c = {left s, right w} ∨
    c = {left s, left w, right x}

theorem containment : Containment base := fun _ h => .inl h

/-- The two MO failures and both CT failures on p. 119. -/
theorem contrasts :
    base {left p, right q} ∧ ¬base {left p, left r, right q} ∧
    base {left s, left t} ∧ ¬base {left s, left t, left u} ∧
    base {left p, left q, right v} ∧ ¬base {left p, right v} ∧
    base {left s, right w} ∧ base {left s, left w, right x} ∧ ¬base {left s, right x} := by
  simp [base, Overlap, swapSide]
  decide

theorem not_weakening : ¬Weakening base := by
  intro h
  apply contrasts.2.1
  have k := h _ {left r} contrasts.1
  rw [Finset.pair_comm (left r) (right q)]
  simpa using k

theorem not_mixed_cut : ¬MixedCut base := by
  intro h
  obtain ⟨pq, _, _, _, pqv, pv, _⟩ := contrasts
  have a : base {right q, left p} := by
    rw [Finset.pair_comm]
    exact pq
  have b : base {left q, left p, right v} := by
    rw [Finset.insert_comm]
    exact pqv
  apply pv
  simpa using h {left p} {left p, right v} q a b

/-- All five explicitations, including the empty succedent case. -/
theorem explicit :
    Derives base {right (imp (atom p) (atom q))} ∧
    Derives base {right (neg (conj (atom s) (atom t)))} ∧
    Derives base {right (imp (conj (atom p) (atom q)) (atom v))} ∧
    Derives base {right (imp (atom s) (atom w))} ∧
    Derives base {right (imp (conj (atom s) (atom w)) (atom x))} := by
  obtain ⟨pq, _, st, _, pqv, _, sw, swx, _⟩ := contrasts
  refine ⟨.impR (s := ∅) ?_, .negR (s := ∅) (.conjL ?_), .impR (s := ∅) (.conjL ?_),
    .impR (s := ∅) ?_, .impR (s := ∅) (.conjL ?_)⟩
  · simpa [liftBase, literal] using Derives.base (I := base) pq
  · simpa [liftBase, literal] using Derives.base (I := base) st
  · simpa [liftBase, literal] using Derives.base (I := base) pqv
  · simpa [liftBase, literal] using Derives.base (I := base) sw
  · simpa [liftBase, literal] using Derives.base (I := base) swx

/-- A material theorem can cease to follow when a premise is added. -/
theorem nonpersistent :
    Derives base {right (imp (atom p) (atom q))} ∧
    ¬Derives base {right (imp (atom p) (atom q)), left (atom r)} := by
  refine ⟨explicit.1, fun h => contrasts.2.1 ?_⟩
  apply (conservative ..).mp
  simpa [liftBase, literal, Finset.pair_comm] using imp_right_iff.mp h

end Toy

/-- Dropping the third premise of [L→] would license a new implication
even over a base satisfying Containment. -/
theorem third_required :
    ∃ I : Base Bool, Containment I ∧
      Derives I {right (atom false)} ∧ Derives I {left (atom true)} ∧
      ¬Derives I {left (imp (atom false) (atom true))} := by
  let I : Base Bool := fun s => Overlap s ∨ s = {right false} ∨ s = {left true}
  have a : I {right false} := .inr (.inl rfl)
  have b : I {left true} := .inr (.inr rfl)
  have c : ¬I {right false, left true} := by
    simp [I, Overlap, swapSide]
    decide
  refine ⟨I, fun _ h => .inl h, ?_, ?_, ?_⟩
  · simpa [liftBase, literal] using Derives.base (I := I) a
  · simpa [liftBase, literal] using Derives.base (I := I) b
  · intro h
    apply c
    apply (conservative ..).mp
    simpa [liftBase, literal] using (imp_left_iff (s := ∅) |>.mp h).2.2

/-! ### A proposed unrestricted reading

We ask what happens if *any* pair of families may interpret an atom and
repeated premises collapse as sets, but conjunction still uses adjunction
on the left. We evaluate just a one-atom base and the one compound needed
for the test. This is a sensitivity check on our reconstruction. It leaves
open which restrictions on allowable contents are intended in the text. -/

namespace Raw

/-- Each of two individual bearers is excluded. The pair need not be. -/
def frame : Base Bool :=
  fun s => Overlap s ∨ s = {left false} ∨ s = {left true}

def premise : Set (Sequent Bool) := {{left false}, {left true}}
def conclusion : Set (Sequent Bool) := {{right false, right true}}

/-- One letter A, with precisely A ⇒ and A ⇒ A. -/
def source : Base Unit := fun s => left () ∈ s

/-- For each side of an atomic context, include the corresponding family
once if A occurs there. An absent side contributes the unit of adjunction. -/
def atomic (s : Sequent Unit) : Set (Sequent Bool) :=
  adjoin (if left () ∈ s then premise else {∅})
    (if right () ∈ s then conclusion else {∅})

theorem premise_good : ∀ t ∈ premise, frame t := by
  simp [premise, frame]

theorem pair_bad : ¬∀ t ∈ adjoin premise premise, frame t := by
  intro all
  have bad : ¬frame {left false, left true} := by
    simp [frame, Overlap, swapSide]
    decide
  apply bad
  apply all
  exact ⟨{left false}, by simp [premise], {left true}, by simp [premise], by simp⟩

theorem atomic_fit (s : Sequent Unit) (h : source s) : ∀ t ∈ atomic s, frame t := by
  change left () ∈ s at h
  unfold atomic
  simp only [h, ↓reduceIte]
  split
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    apply Or.inl
    apply (overlap_iff _).mpr
    simp only [premise, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    change y = {right false, right true} at hy
    subst y
    rcases hx with rfl | rfl
    · exact ⟨false, by simp, by simp⟩
    · exact ⟨true, by simp, by simp⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    change y = ∅ at hy
    simpa [hy] using premise_good x hx

end Raw

open Raw

theorem not_idempotent : Robust frame (adjoin premise premise) ≠ Robust frame premise := by
  intro same
  have good : Robust frame premise ∅ := by simpa [Robust] using premise_good
  rw [← same] at good
  apply pair_bad
  simpa [Robust] using good

/-- In this proposed unrestricted reading the atomic implications hold,
yet the proof of A ∧ A ⇒ is missed. The last conjunct uses exactly the
premisory clause for conjunction on p. 218 and the empty right side. -/
theorem unrestricted_failure :
    Containment frame ∧ ¬frame ∅ ∧
    frame {left false, left true, right false, right true} ∧
    Containment source ∧ (∀ s, source s → ∀ t ∈ atomic s, frame t) ∧
    Derives source {left (conj (atom ()) (atom ()))} ∧
    ¬∀ t ∈ adjoin premise premise, frame t := by
  refine ⟨fun _ h => .inl h, by simp [frame, Overlap], ?_, ?_, atomic_fit, ?_, pair_bad⟩
  · exact .inl ((overlap_iff _).mpr ⟨false, by simp, by simp⟩)
  · intro s h
    obtain ⟨a, ha, _⟩ := (overlap_iff _).mp h
    exact ha
  · refine .conjL (s := ∅) ?_
    have a : source {left ()} := by simp [source]
    simpa [liftBase, literal] using Derives.base (I := source) a

/-- Page 111 uses the cut formula already present on one side of a good
sequent. Explicitly exclude the case where both sides are empty (p. 212). -/
theorem weakening_of_mixed_cut {I : Base α} (empty : ¬I ∅)
    (contains : Containment I) (cut : MixedCut I) : Weakening I := by
  intro s t good
  have ne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp (by
    intro h
    exact empty (h ▸ good))
  obtain ⟨a | a, ha⟩ := ne
  · have overlap : I (insert (right a) (s ∪ t)) :=
      contains _ ((overlap_iff _).mpr
        ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left _ ha), Finset.mem_insert_self ..⟩)
    have second : I (insert (left a) s) := by rwa [Finset.insert_eq_of_mem ha]
    have h := cut _ _ a overlap second
    rwa [Finset.union_comm, ← Finset.union_assoc, Finset.union_self] at h
  · have overlap : I (insert (left a) (s ∪ t)) :=
      contains _ ((overlap_iff _).mpr
        ⟨a, Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)⟩)
    have first : I (insert (right a) s) := by rwa [Finset.insert_eq_of_mem ha]
    have h := cut _ _ a first overlap
    rwa [← Finset.union_assoc, Finset.union_self] at h

/-- A distinct control. Close just the two links p ⇒ q and q ⇒ r and
instances of Containment under all additions. The chain still fails. -/
theorem weakening_without_cut :
    ∃ I : Base Toy.Atom, Containment I ∧ ¬I ∅ ∧ Weakening I ∧ ¬MixedCut I := by
  open Toy.Atom in
    let I : Base Toy.Atom := fun s => Overlap s ∨
      (left p ∈ s ∧ right q ∈ s) ∨ (left q ∈ s ∧ right r ∈ s)
    refine ⟨I, fun _ h => .inl h, by simp [I, Overlap], ?_, ?_⟩
    · rintro s t (⟨a, h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩)
      · exact .inl ⟨a, Finset.mem_union_left t h, Finset.mem_union_left t k⟩
      · exact .inr (.inl ⟨Finset.mem_union_left t h, Finset.mem_union_left t k⟩)
      · exact .inr (.inr ⟨Finset.mem_union_left t h, Finset.mem_union_left t k⟩)
    · intro cut
      have h := cut {left p} {right r} q (.inr (.inl ⟨by simp, by simp⟩))
        (.inr (.inr ⟨by simp, by simp⟩))
      simp [I, Overlap, swapSide] at h

end Philosophy.Logic.Reasons
end
