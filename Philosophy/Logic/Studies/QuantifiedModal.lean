module

public import Philosophy.Arguments.Ontological.ScottKB

/-!
# Quantifiers across accessible worlds

James Garson, *Modal Logic*, §16, and Roberta Ballarin, *Ruth Barcan Marcus*,
§6, give the two standard forms of the Barcan schemes. Ruth C. Barcan's
1946 calculus uses strict implication in axiom 11 and theorem 37. Here we
test the modern semantic inferences directly at each world.

We use the varying-domain semantics of the library's Scott reconstruction.
An individual is drawn from an outer type I. The predicate e x w says that
x belongs to the quantifier domain at w. An assignment keeps the same x
through a modal step, even where x falls outside the local domain. We allow
all predicates on individuals and worlds, including membership itself.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.QuantifiedModal

open Philosophy.Arguments.Ontological.ScottKB
open Philosophy.Arguments.Ontological.ScottKB.Varying

variable {W I : Type}

def allAt (e p : Property W I) : Sentence W := fun w => ∀ x, e x w → p x w

/-- ∀x □P(x) → □∀x P(x) -/
def Barcan (r : Access W) (e : Property W I) :=
  ∀ p w, allAt e (fun x => box r (p x)) w → box r (allAt e p) w

/-- □∀x P(x) → ∀x □P(x) -/
def ConverseBarcan (r : Access W) (e : Property W I) :=
  ∀ p w, box r (allAt e p) w → allAt e (fun x => box r (p x)) w

def NoGrowth (r : Access W) (e : Property W I) :=
  ∀ w v, r w v → ∀ x, e x v → e x w

def NoLoss (r : Access W) (e : Property W I) :=
  ∀ w v, r w v → ∀ x, e x w → e x v

/-- For necessity of the restriction, test membership at the starting
world as a property that stays fixed across the move. -/
theorem barcan_iff (r : Access W) (e : Property W I) :
    Barcan r e ↔ NoGrowth r e := by
  constructor
  · intro h w v a
    exact h (fun x _ => e x w) w (fun _ b _ _ => b) v a
  · exact fun h _ w b v a x c => b x (h w v a x c) v a

/-- Every local individual belongs to its own domain. Moving this
truism inside the quantifier forces every current individual to persist. -/
theorem converse_iff (r : Access W) (e : Property W I) :
    ConverseBarcan r e ↔ NoLoss r e := by
  constructor
  · intro h w v a x b
    exact h e w (fun _ _ _ c => c) x b v a
  · exact fun h _ w b x c v a => b v a x (h w v a x c)

/-- Test the diamond forms separately. A predicate picking out one
individual at one world prevents the witness from silently changing. -/
theorem possible_iff (r : Access W) (e : Property W I) :
    (∀ p w, dia r (exAt e p) w → exAt e (fun x => dia r (p x)) w) ↔
      Barcan r e := by
  rw [barcan_iff]
  constructor
  · intro h w v a x b
    obtain ⟨y, c, _, _, same⟩ := h (fun y _ => y = x) w ⟨v, a, x, b, rfl⟩
    exact same ▸ c
  · rintro h p w ⟨v, a, x, b, c⟩
    exact ⟨x, h w v a x b, v, a, c⟩

theorem converse_possible_iff (r : Access W) (e : Property W I) :
    (∀ p w, exAt e (fun x => dia r (p x)) w → dia r (exAt e p) w) ↔
      ConverseBarcan r e := by
  rw [converse_iff]
  constructor
  · intro h w v a x b
    obtain ⟨u, _, y, c, rfl, rfl⟩ :=
      h (fun y u => y = x ∧ u = v) w ⟨x, b, v, a, rfl, rfl⟩
    exact c
  · rintro h p w ⟨x, b, v, a, c⟩
    exact ⟨v, a, x, h w v a x b, c⟩

/-- The schemes together require agreement along edges. Two disconnected
worlds need not have the same domain. -/
theorem both_iff (r : Access W) (e : Property W I) :
    Barcan r e ∧ ConverseBarcan r e ↔ ∀ w v, r w v → ∀ x, e x w ↔ e x v := by
  rw [barcan_iff, converse_iff]
  exact ⟨fun h w v a x => ⟨h.2 w v a x, h.1 w v a x⟩,
    fun h => ⟨fun w v a x => (h w v a x).mpr, fun w v a x => (h w v a x).mp⟩⟩

theorem symmetric_iff {r : Access W} (sym : B r) (e : Property W I) :
    Barcan r e ↔ ConverseBarcan r e := by
  rw [barcan_iff, converse_iff]
  exact ⟨fun h w v a => h v w (sym w v a), fun h w v a => h v w (sym w v a)⟩

/-! ## Keep the two domains and change only the direction

At false only the first individual exists. At true both exist.
Tests.directed allows waiting everywhere and a move from false to true.
-/

def backward : Access Bool := fun w v => Tests.directed v w

theorem reverse_move :
    (ConverseBarcan Tests.directed population ∧ ¬Barcan Tests.directed population) ∧
    (Barcan backward population ∧ ¬ConverseBarcan backward population) := by
  have keep : NoLoss Tests.directed population := by
    rintro w v (hw | hv) x (hx | hw')
    · exact Or.inl hx
    · exact False.elim (Bool.false_ne_true (hw.symm.trans hw'))
    · exact Or.inl hx
    · exact Or.inr hv
  have fail : ¬NoGrowth Tests.directed population := by
    intro h
    have a := h false true (Or.inl rfl) true (Or.inr rfl)
    simp [population] at a
  exact ⟨⟨(converse_iff _ _).mpr keep, fun h => fail ((barcan_iff _ _).mp h)⟩,
    ⟨(barcan_iff _ _).mpr (fun w v => keep v w),
      fun h => fail (fun w v => (converse_iff _ _).mp h v w)⟩⟩

/-! ## Which individual could be Godlike?

Scott's possibility argument yields ◇∃x G(x). The following extra step
asks for a current individual as witness. We do not attribute it to Scott.
-/

theorem present_candidate {r : Access W} {e : Property W I} {p : Positive W I}
    (a1 : A1a p) (a2 : a2At e r p) (a3 : A3 p) (domains : NoGrowth r e) :
    valid (exAt e (fun x => dia r (G p x))) :=
  fun w => (possible_iff r e).mpr ((barcan_iff r e).mpr domains) (G p) w
    (c_at a1 a2 a3 w)

/-- In the existing model even all six positivity postulates and inhabited
domains leave the only possible candidate outside the starting domain. -/
theorem newcomer :
    Theory population Tests.directed atTrue ∧
    dia Tests.directed (exAt population (G atTrue)) false ∧
    ¬exAt population (fun x => dia Tests.directed (G atTrue x)) false := by
  have sc := varying_countermodel_k.1
  refine ⟨sc, c_at sc.a1a sc.a2 sc.a3 false, ?_⟩
  rintro ⟨x, hx, v, _, g⟩
  have eq : x = true := g (fun y _ => y = true) rfl
  simp [eq, population] at hx

end Philosophy.Logic.Studies.QuantifiedModal
