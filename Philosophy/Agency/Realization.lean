module

public import Philosophy.Arguments.MultipleRealizability.Reconstruction
public import Philosophy.Arguments.ConsequenceArgument.Reconstruction

/-!
# What can one coarse description tell us?

Fodor, *Special Sciences* (1974), pp. 110–112, distinguishes the physical
disjunction associated with a higher-level kind from the laws connecting
its realizers. Putnam, *Philosophy and our Mental Life* (1975), pp. 127–129,
discusses different mechanisms preserving the same functional organization.
List, *Free Will, Determinism, and the Possibility of Doing Otherwise*
(2014), §5 n. 36, cites both, with a qualification about realistic reduction.

The bridge below concerns the extension of a predicate. The earlier
multiple-realizability study allows arbitrary unions of label classes.
That idealization says nothing about which predicates are projectible
in science. A second question concerns how the underlying states evolve.
The machine is the library’s illustration of preserved organization.
-/

@[expose] public section
namespace Philosophy.Agency.Realization

open Philosophy.Arguments.MultipleRealizability.Reconstruction
open Philosophy.Arguments.ConsequenceArgument.Reconstruction.Levels

variable {X A : Type}

/-- Some label has more than one realizer. -/
def Multiple (σ : X → A) : Prop := ∃ x y, x ≠ y ∧ σ x = σ y

/-- At least two labels are actually realized. -/
def Varies (σ : X → A) : Prop := ∃ x y, σ x ≠ σ y

/-- Vocabulary in the multiple-realizability study corresponds exactly
to the descent criterion of the consequence-argument study. -/
theorem correlate_iff_descends (σ : X → A) (p : X → Prop) :
    Correlate p (unions σ) ↔ Descends σ p := by
  rw [disjunction_iff, descends_iff_constant]
  exact ⟨fun h x y e => ⟨h x y e, h y x e.symm⟩, fun h x y e => (h x y e).mp⟩

/-- If an occupied class cannot be picked out by one fine label, two
realizers of that class must differ. The class here is a fibre of σ. -/
theorem multiple_of_no_single {K : Type} (σ : X → A) (label : X → K) (a : X)
    (no : ¬Correlate (fun x => σ x = σ a) (atoms label))
    (refines : ∀ x y, label x = label y → σ x = σ y) :
    Multiple σ := by
  apply Classical.byContradiction
  intro injective
  apply no
  apply (single_iff label (p := fun x => σ x = σ a) (a := a) rfl).mpr
  refine ⟨fun x y e h => (refines x y e).symm.trans h, ?_⟩
  intro x e
  have same : x = a := Classical.byContradiction (fun ne => injective ⟨x, a, ne, e⟩)
  exact congrArg label same

/-- A deterministic transition whose projected value is fixed by its
present label licenses transfer of all claims about the next label. -/
theorem transfer_of_factor (σ : X → A) (step : X → X) (next : A → A)
    (factor : ∀ x, σ (step x) = next (σ x)) (h : X) (p : A → Prop) :
    Necessary id h (fun x => p (σ (step x))) →
    Necessary σ h (fun x => p (σ (step x))) := by
  apply (transfer_iff_stable step σ).mpr _ h p
  intro x y e
  rw [factor, factor, e]

namespace Machine

/-- The original alarm predicate is one occupied class of this view. -/
def alarm (x : Physical) := (readRole x).alarm

theorem multiple_alarm : Multiple alarm := by
  apply multiple_of_no_single alarm fine a
  · exact multiple_realization.2.2.2.2.1
  · rintro ⟨d, w, m⟩ ⟨e, u, n⟩ same
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    cases d <;> rfl

theorem multiple_role : Multiple readRole := by
  refine ⟨a, b, ?_, rfl⟩
  exact fun e => multiple_realization.2.2.2.1 (congrArg fine e)

theorem different_roles : Varies readRole :=
  ⟨a, ⟨.mammal, false, true⟩, fun e => (Ne.symm Bool.false_ne_true) (congrArg Role.alarm e)⟩

/-- With a fixed input, the library’s realizers preserve the functional
transition, so even a many-to-one role map licenses one-step transfer. -/
theorem fixed_input (i : Input) (h : Physical) (p : Role → Prop) :
    Necessary id h (fun x => p (readRole (update x i))) →
    Necessary readRole h (fun x => p (readRole (update x i))) :=
  transfer_of_factor readRole (fun x => update x i) (fun r => functionalStep r i)
    (fun x => (realizes x i).1) h p

end Machine

end Philosophy.Agency.Realization
end
