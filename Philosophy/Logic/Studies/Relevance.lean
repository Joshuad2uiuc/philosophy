module

public import Std

/-!
# Two tests for implication

Edwin Mares, SEP, “Relevance Logic”, introduction and §1, presents the
Routley–Meyer ternary clause. We use its functional case, where Rabc
means that combining a and b gives c. Urquhart's semilattice models
motivate the distinguished point and the laws for combination. See
Greg Restall, *Geometric Models for Relevant Logics* (2020), §1, pp. 2–3.

Heinrich Wansing, SEP, “Connexive Logic”, introduction and §4.5.1, gives
the two support clauses for his constructive system C. We use independent,
persistent supports. The examples compare these with the N4 clause and
with ordinary material implication. There is no translation assumed
between the two studies.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Relevance

namespace Relevant

/-- Leave the combination laws open to test what the schemata require.
The semilattice case has associativity, commutativity and idempotence. -/
structure Frame (W : Type) where
  zero : W
  join : W → W → W
  unitL : ∀ x, join zero x = x
  unitR : ∀ x, join x zero = x

variable {W : Type} (F : Frame W)

/-- Propositions may distinguish any points. Application can move to a
different point. Test validity at zero, allowing arbitrary valuations. -/
def arrow (A B : W → Prop) (x : W) := ∀ y, A y → B (F.join x y)

theorem at_zero (A B : W → Prop) :
    arrow F A B F.zero ↔ ∀ x, A x → B x := by
  simp [arrow, F.unitL]

/-- Can we supply the argument before the function? Testing singleton
propositions recovers the precise condition on the two inputs. -/
theorem application_iff :
    (∀ A B, arrow F A (arrow F (arrow F A B) B) F.zero) ↔
      ∀ x y, F.join x y = F.join y x := by
  constructor
  · intro law x y
    have h := (at_zero F ..).mp (law (fun z => z = x) (fun z => z = F.join y x)) x rfl
    exact h y (by rintro _ rfl; rfl)
  · intro swap A B
    rw [at_zero]
    intro x hx y hy
    rw [swap]
    exact hy x hx

/-- Contracting two uses to one requires idempotence in the associative
case. In the converse direction a singleton input forces the equation. -/
theorem contraction_iff
    (assoc : ∀ x y z, F.join (F.join x y) z = F.join x (F.join y z)) :
    (∀ A B, arrow F (arrow F A (arrow F A B)) (arrow F A B) F.zero) ↔
      ∀ x, F.join x x = x := by
  constructor
  · intro law x
    have h := (at_zero F ..).mp (law (fun z => z = x) (fun z => z = F.join x x)) F.zero
    have two : arrow F (fun z => z = x)
        (arrow F (fun z => z = x) (fun z => z = F.join x x)) F.zero := by
      rintro _ rfl _ rfl
      rw [F.unitL]
    have e := h two x rfl
    rw [F.unitL] at e
    exact e.symm
  · intro idem A B
    rw [at_zero]
    intro x h y hy
    have k := h y hy y hy
    rwa [assoc, idem] at k

/-- A genuine two-point semilattice. -/
def bits : Frame Bool where
  zero := false
  join := Bool.or
  unitL := by decide
  unitR := by decide

/-- The inner identity holds at zero but can fail after combining information.
The same model also defeats the material implication paradox A → (B → A). -/
theorem identity_boundary :
    let A := fun b : Bool => b = true
    let B := fun b : Bool => b = false
    (∀ P, arrow bits P P bits.zero) ∧
    ¬arrow bits A (arrow bits B B) bits.zero ∧
    ¬arrow bits B (arrow bits A B) bits.zero := by
  intro A B
  refine ⟨fun P => (at_zero _ _ _).mpr (fun _ h => h), ?_, ?_⟩
  · intro h
    exact Bool.noConfusion (show true = false from h true rfl false rfl)
  · intro h
    exact Bool.noConfusion (show true = false from h false rfl true rfl)

/-- Changing to counting preserves exchange but separates the two schemata. -/
theorem counting :
    let N : Frame Nat := ⟨0, Nat.add, Nat.zero_add, Nat.add_zero⟩
    (∀ A B, arrow N A (arrow N (arrow N A B) B) N.zero) ∧
    ¬∀ A B, arrow N (arrow N A (arrow N A B)) (arrow N A B) N.zero := by
  intro N
  refine ⟨(application_iff N).mpr Nat.add_comm, ?_⟩
  intro law
  have h : 1 + 1 = (1 : Nat) := (contraction_iff N Nat.add_assoc).mp law 1
  contradiction

end Relevant

namespace Connexive

structure Frame (W : Type) where
  inhabited : Nonempty W
  grows : W → W → Prop
  refl : ∀ x, grows x x
  trans : ∀ {x y z}, grows x y → grows y z → grows x z

variable {W : Type} {F : Frame W}

/-- A proposition in C. Both coordinates persist as information grows. -/
structure Claim (F : Frame W) where
  pos : W → Prop
  neg : W → Prop
  keepPos : ∀ {x y}, F.grows x y → pos x → pos y
  keepNeg : ∀ {x y}, F.grows x y → neg x → neg y

variable (A B : Claim F)

def Valid := ∀ x, A.pos x

def deny : Claim F := ⟨A.neg, A.pos, A.keepNeg, A.keepPos⟩

def both : Claim F where
  pos x := A.pos x ∧ B.pos x
  neg x := A.neg x ∨ B.neg x
  keepPos h k := ⟨A.keepPos h k.1, B.keepPos h k.2⟩
  keepNeg h k := k.imp (A.keepNeg h) (B.keepNeg h)

def either : Claim F where
  pos x := A.pos x ∨ B.pos x
  neg x := A.neg x ∧ B.neg x
  keepPos h k := k.imp (A.keepPos h) (B.keepPos h)
  keepNeg h k := ⟨A.keepNeg h k.1, B.keepNeg h k.2⟩

/-- Wansing's C tests both coordinates at every extension. -/
def arrow : Claim F where
  pos x := ∀ y, F.grows x y → A.pos y → B.pos y
  neg x := ∀ y, F.grows x y → A.pos y → B.neg y
  keepPos h k y g := k y (F.trans h g)
  keepNeg h k y g := k y (F.trans h g)

/-- Change only the negative clause to the one used in N4. -/
def nelson : Claim F where
  pos := (arrow A B).pos
  neg x := A.pos x ∧ B.neg x
  keepPos := (arrow A B).keepPos
  keepNeg h k := ⟨A.keepPos h k.1, B.keepNeg h k.2⟩

/-- Both forms of Aristotle's and Boethius' theses hold on every frame.
With ordinary material implication a false antecedent defeats AT′ and BT. -/
theorem theses :
    Valid (deny (arrow (deny A) A)) ∧ Valid (deny (arrow A (deny A))) ∧
    Valid (arrow (arrow A B) (deny (arrow A (deny B)))) ∧
    Valid (arrow (arrow A (deny B)) (deny (arrow A B))) ∧
    ¬(¬(False → ¬False)) ∧ ¬((False → True) → ¬(False → ¬True)) :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun k => k (fun h => h.elim), fun k => k (fun _ => trivial) (fun h => h.elim)⟩

/-- A two-stage information state. A and the denial of B arrive together.
At the first stage C can already deny the conditional. In N4 denial must
wait. In both readings the positive test fails at the first stage. -/
theorem advance_denial :
    let K : Frame Bool := ⟨⟨false⟩, fun x y => x = true → y = true,
      fun _ h => h, fun g h e => h (g e)⟩
    let A : Claim K := ⟨fun x => x = true, fun _ => False, fun h => h, fun _ h => h⟩
    let B := deny A
    (arrow A B).neg false ∧ ¬(nelson A B).neg false ∧ (nelson A B).neg true ∧
      ¬(arrow A B).pos false ∧ ¬(nelson A B).pos false := by
  intro K A B
  refine ⟨fun _ _ h => h, fun h => Bool.noConfusion h.1, ⟨rfl, rfl⟩, ?_, ?_⟩
  all_goals exact fun h => h true (fun _ => rfl) rfl

/-- The example in SEP §4.5.1. A particular conditional and its denial
are both valid. A separate one-state model blocks explosion. -/
theorem contradiction_boundary :
    let C := arrow (both A (deny A)) (either (deny A) A)
    Valid C ∧ Valid (deny C) ∧
    ∃ (K : Frame Unit) (P Q : Claim K), Valid P ∧ Valid (deny P) ∧
      ¬Valid Q ∧ ¬Valid (arrow (both P (deny P)) Q) := by
  intro C
  let K : Frame Unit := ⟨⟨()⟩, fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩
  let constant (X : Prop) : Claim K :=
    ⟨fun _ => X, fun _ => X, fun _ h => h, fun _ h => h⟩
  exact ⟨fun _ _ _ h => .inr h.1, fun _ _ _ h => ⟨h.1, h.2⟩,
    K, constant True, constant False, fun _ => trivial, fun _ => trivial,
    fun h => h (), fun h => h () () trivial ⟨trivial, trivial⟩⟩

end Connexive
end Philosophy.Logic.Studies.Relevance
end
