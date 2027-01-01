module

public import Philosophy.Logic.Studies.Modal

/-!
# Löb's axiom and a modal fixed point

Rineke Verbrugge, *Provability Logic*, Stanford Encyclopedia of Philosophy,
§§2.1–2.2 and 3.1, gives the GL axiom, a fixed point for "I am unprovable"
and the frame characterization. Here we test the modal principles directly.
We use accessibility induction for converse well-foundedness. No formal
arithmetical theory or representation of its proof predicate is assumed.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Provability

open Philosophy.Logic.Studies.Modal

variable {W : Type}

/-- The distinctive scheme of GL, □(□p → p) → □p. -/
def Lob (r : Frame W) :=
  ∀ p x, box r (fun y => box r p y → p y) x → box r p x

def converse (r : Frame W) : Frame W := fun y x => r x y

/-- Substituting p ∧ □p in Löb's axiom recovers axiom 4. Using the
induction predicate itself as a valuation then detects well-foundedness. -/
theorem lob_iff (r : Frame W) :
    Lob r ↔ Transitive r ∧ WellFounded (converse r) := by
  constructor
  · intro l
    constructor
    · apply (four_iff r).mp
      intro p x h y e
      have a := l (fun z => p z ∧ box r p z) x
        (fun z f b => ⟨h z f, fun t g => (b t g).1⟩) y e
      exact a.2
    · constructor
      intro x
      exact Acc.intro x (l (Acc (converse r)) x (fun y _ b => Acc.intro y b))
  · rintro ⟨trans, wf⟩ p x h y e
    exact wf.induction (C := fun t => r x t → p t) y
      (fun t ih f => h t f (fun z g => ih z g (trans x t z f g))) e

/-- A natural-number height that falls along every edge gives induction,
even when heights have no common finite bound. -/
theorem of_rank (r : Frame W) (rank : W → Nat) (h : Transitive r)
    (falls : ∀ x y, r x y → rank y < rank x) : Lob r := by
  apply (lob_iff r).mpr
  exact ⟨h, Subrelation.wf (fun {y x} e => falls x y e) (measure rank).wf⟩

/-- Reversing the natural-number order gives each starting point finite
height. In the forward direction, every successor has another successor.
Then □⊥ is false everywhere, so □(□⊥ → ⊥) holds while □⊥ fails. -/
theorem two_orders :
    Lob (fun x y : Nat => y < x) ∧ Transitive (fun x y : Nat => x < y) ∧
    ¬Lob (fun x y : Nat => x < y) := by
  refine ⟨of_rank _ id (fun _ _ _ a b => Nat.lt_trans b a) (fun _ _ e => e),
    fun _ _ _ => Nat.lt_trans, fun h => ?_⟩
  exact h (fun _ => False) 0 (fun y _ b => b (y+1) (Nat.lt_succ_self y)) 1
    (Nat.lt_succ_self 0)

/-- Removing the shortcut from a three-point chain preserves decreasing
height. The two remaining edges force a failure of transitivity. -/
def step (x y : Fin 3) := x.val = y.val + 1

theorem missing_shortcut :
    WellFounded (converse step) ∧ ¬Lob step := by
  refine ⟨Subrelation.wf ?_ (measure (fun z : Fin 3 => z.val)).wf, fun h => ?_⟩
  · intro y x e
    change x.val = y.val + 1 at e
    change y.val < x.val
    rw [e]
    exact Nat.lt_succ_self _
  · have e := ((lob_iff step).mp h).1 2 1 0 rfl rfl
    exact (by unfold step; decide : ¬step 2 0) e

def unprovable (r : Frame W) (p : W → Prop) := fun x => ¬box r p x

def bottom (_ : W) := False

def Fixed (r : Frame W) (p : W → Prop) := ∀ x, p x ↔ unprovable r p x

/-- The specific equation p ↔ ¬□p has solution ¬□⊥. Any other
solution agrees on every world, without an assumption of finiteness. -/
theorem fixed_point {r : Frame W} (l : Lob r) :
    Fixed r (unprovable r bottom) ∧
      ∀ p, Fixed r p → ∀ x, p x ↔ unprovable r bottom x := by
  constructor
  · intro x
    exact ⟨fun h b => h (l bottom x b), fun h b => h (fun y e => False.elim (b y e))⟩
  · intro p f x
    rw [f x]
    constructor
    · exact fun h b => h (fun y e => False.elim (b y e))
    · intro h b
      exact h (l bottom x (fun y e c => (f y).mp (b y e) (fun z a => False.elim (c z a))))

end Philosophy.Logic.Studies.Provability
