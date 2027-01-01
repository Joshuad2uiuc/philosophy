module

public import Std

/-!
# Hempel — The ravens paradox

Does a green leaf confirm that every raven is black even if seeing it lowers the probability of
that claim?
-/

@[expose] public section
namespace Philosophy.Arguments.Ravens

namespace Reconstruction

universe u
variable {ι : Type u}

-- Keep the antecedent and consequent distinct. Confirmation can be
-- sensitive to presentation even when the material conditionals agree.
abbrev Test (ι : Type u) := (ι → Prop) → (ι → Prop) → ι → Prop

def Positive (C : Test ι) : Prop :=
  ∀ P Q x, P x → Q x → C P Q x

def Equivalent (C : Test ι) : Prop :=
  ∀ P Q R S, (∀ i, (P i → Q i) ↔ (R i → S i)) → ∀ x, C P Q x ↔ C R S x

def NoViolation (C : Test ι) : Prop :=
  ∀ P Q x, P x → ¬ Q x → ¬ C P Q x

def conforms : Test ι := fun P Q x => P x → Q x

def instanceOnly : Test ι := fun P Q x => P x ∧ Q x

theorem contraposition (P Q : ι → Prop) :
    (∀ i, P i → Q i) ↔ (∀ i, ¬ Q i → ¬ P i) := by
  constructor
  · exact fun h i hn hp => hn (h i hp)
  · exact fun h i hp => Classical.byContradiction (fun hn => h i hn hp)

theorem ravens {C : Test ι} (pos : Positive C) (eqv : Equivalent C)
    (raven black : ι → Prop) (x : ι) (light : ¬ black x) (other : ¬ raven x) :
    C raven black x := by
  have eq := eqv raven black (fun i => ¬ black i) (fun i => ¬ raven i)
    (fun i => ⟨fun f nq p => nq (f p),
      fun f p => Classical.byContradiction (fun nq => f nq p)⟩) x
  exact eq.mpr (pos _ _ x light other)

-- Hempel's expanded presentation with a tautological antecedent.
theorem all_conforming {C : Test ι} (pos : Positive C) (eqv : Equivalent C)
    (P Q : ι → Prop) (x : ι) : (P x → Q x) → C P Q x := by
  let A := fun i => P i ∨ ¬ P i
  let B := fun i => ¬ P i ∨ Q i
  have eq : ∀ i, (P i → Q i) ↔ (A i → B i) := by
    intro i
    unfold A B
    grind
  intro hx
  apply (eqv P Q A B eq x).mpr
  exact pos A B x (Classical.em _) ((eq x).mp hx (Classical.em _))

theorem unique_local_test (C : Test ι) :
    (Positive C ∧ Equivalent C ∧ NoViolation C) ↔ C = conforms := by
  constructor
  · rintro ⟨pos, eqv, reject⟩
    funext P Q x
    apply propext
    exact ⟨fun hc hp => Classical.byContradiction (fun hn => reject P Q x hp hn hc),
      all_conforming pos eqv P Q x⟩
  · rintro rfl
    exact ⟨fun _ _ _ _ h _ => h, fun _ _ _ _ h x => h x,
      fun _ _ _ hp hn f => hn (f hp)⟩

theorem nicod_alone : Positive (@instanceOnly Bool) ∧ ¬ Equivalent (@instanceOnly Bool) := by
  refine ⟨fun _ _ _ hp hq => ⟨hp,hq⟩, ?_⟩
  intro h
  have hc := ravens (C := instanceOnly) (fun _ _ _ hp hq => ⟨hp,hq⟩) h
    (fun _ => False) (fun _ => False) false id id
  exact hc.1

-- Natural weights for a joint distribution. The four cells are H&E,
-- H&not-E, not-H&E, not-H&not-E. Compare posterior and prior exactly.
structure Joint where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

def Joint.total (j : Joint) := j.a + j.b + j.c + j.d
def Joint.seen (j : Joint) := j.a + j.c
def Joint.good (j : Joint) := j.a + j.b

def Raises (j : Joint) : Prop := j.good * j.seen < j.a * j.total
def Lowers (j : Joint) : Prop := j.a * j.total < j.good * j.seen
def Neutral (j : Joint) : Prop := 0 < j.seen ∧ j.a * j.total = j.good * j.seen

theorem raises_iff (j : Joint) : Raises j ↔ j.b * j.c < j.a * j.d := by
  simp [Raises, Joint.good, Joint.seen, Joint.total, Nat.add_mul, Nat.mul_add, Nat.mul_comm j.b j.a]
  omega

theorem strict_means_defined (j : Joint) (h : Raises j ∨ Lowers j) :
    0 < j.seen ∧ 0 < j.total := by
  have hs : 0 < j.seen := by
    apply Classical.byContradiction
    intro hn
    have ha : j.a = 0 := by unfold Joint.seen at hn; omega
    have hz := Nat.eq_zero_of_not_pos hn
    simp [Raises, Lowers, ha, hz] at h
  unfold Joint.seen at hs
  unfold Joint.total
  exact ⟨hs, by omega⟩

-- In a product distribution the observed item is either the selected
-- conforming kind (s), another conforming kind (o), or a violation (v).
-- g and b give the weight of good and bad configurations of all other items.
def independent (s o v g b : Nat) : Joint :=
  ⟨s*g, o*g, s*b, o*b + v*(g+b)⟩

theorem gain_identity (s o v g b : Nat) :
    let j := independent s o v g b
    j.a * j.d = j.b * j.c + s*g*v*(g+b) := by
  simp only [independent]
  grind

theorem independent_raises (s o v g b : Nat) :
    Raises (independent s o v g b) ↔ 0 < s ∧ 0 < g ∧ 0 < v := by
  rw [raises_iff, gain_identity]
  constructor
  · intro h
    have hp : 0 < s*g*v*(g+b) := by omega
    have hsgv := Nat.pos_of_mul_pos_right hp
    have hsg := Nat.pos_of_mul_pos_right hsgv
    exact ⟨Nat.pos_of_mul_pos_right hsg, Nat.pos_of_mul_pos_left hsg,
      Nat.pos_of_mul_pos_left hsgv⟩
  · rintro ⟨hs,hg,hv⟩
    have hp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hs hg) hv) (show 0 < g+b by omega)
    omega

theorem posterior_other_items (s o v g b : Nat) :
    let j := independent s o v g b
    j.a * (g+b) = g * j.seen := by
  simp only [independent, Joint.seen]
  grind

-- If we already know the item is a nonraven, no color can violate H.
theorem known_nonraven (s o g b : Nat) (hs : 0 < s) (ht : 0 < g+b) :
    Neutral (independent s o 0 g b) := by
  constructor
  · simpa [independent, Joint.seen, Nat.mul_add] using Nat.mul_pos hs ht
  · simp only [independent, Joint.seen, Joint.total, Joint.good]
    grind

-- A correlated prior over genuine two-object worlds. Each weight can vary.
inductive Kind where
  | greenLeaf | blackRaven | paleRaven
deriving DecidableEq

def isRaven (k : Kind) := k != .greenLeaf
def isBlack (k : Kind) := k == .blackRaven

abbrev World := Bool → Kind

def hypothesis (w : World) : Bool :=
  [false,true].all (fun x => !(isRaven (w x)) || isBlack (w x))

def leafEvidence (w : World) : Bool :=
  !(isBlack (w false)) && !(isRaven (w false))

theorem hypothesis_correct (w : World) :
    hypothesis w = true ↔ ∀ x, isRaven (w x) = true → isBlack (w x) = true := by
  simp [hypothesis, Bool.forall_bool]
  grind

def world (x y : Kind) : World := fun i => if i then y else x

def tally : List (World × Nat) → Joint
  | [] => ⟨0,0,0,0⟩
  | (w,n)::ws =>
    let j := tally ws
    match hypothesis w, leafEvidence w with
    | true, true => {j with a := n+j.a}
    | true, false => {j with b := n+j.b}
    | false, true => {j with c := n+j.c}
    | false, false => {j with d := n+j.d}

def population (j : Joint) : List (World × Nat) :=
  [(world .greenLeaf .blackRaven, j.a), (world .blackRaven .blackRaven, j.b),
   (world .greenLeaf .paleRaven, j.c), (world .blackRaven .paleRaven, j.d)]

theorem every_table_realized (j : Joint) : tally (population j) = j := by
  cases j
  rfl

theorem green_leaf_lowers :
    let j := tally (population ⟨1,3,3,1⟩)
    j.total = 8 ∧ j.good = 4 ∧ j.seen = 4 ∧ j.a = 1 ∧ Lowers j := by
  simp only [every_table_realized, Lowers, Joint.total, Joint.good, Joint.seen]
  decide

end Reconstruction

end Philosophy.Arguments.Ravens
end
