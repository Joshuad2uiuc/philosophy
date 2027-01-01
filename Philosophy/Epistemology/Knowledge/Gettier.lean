module

public import Philosophy.Arguments.Gettier.Reconstruction

/-!
# Edmund Gettier (1963), Case II

Smith uses the offer of a ride. Brown's whereabouts settle the truth of
one of the resulting disjunctions. Keep the evidence, the truth and the
verdict on knowledge separable when subsequent authors change the test.
-/

@[expose] public section
namespace Philosophy.Epistemology.Knowledge.Gettier

open Philosophy.Arguments.Gettier.Reconstruction

/-- The three questions in the traditional analysis. -/
structure Belief where
  content : Prop
  accepted : Prop
  justified : Prop

def Belief.JTB (b : Belief) : Prop := b.content ∧ b.accepted ∧ b.justified

/-- Project an adopted deduction into the vocabulary of the analysis.
The original evidence model can have a justified but false starting belief. -/
def fromRoute {W O : Type} {p : Claim W} (m : Evidence W O) (w : W)
    (d : Route W O p) : Belief :=
  ⟨p w, d.Believes m w, d.Warrant m w⟩

theorem from_route_iff {W O : Type} {p : Claim W} (m : Evidence W O) (w : W)
    (d : Route W O p) : (fromRoute m w d).JTB ↔ d.JTB m w :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- (g), (h) or (i), with the same evidence and the same actual world. -/
def conclusion (c : Ford.City) : Belief :=
  fromRoute Ford.evidence Ford.actual (Ford.reasoning c)

theorem only_barcelona (c : Ford.City) :
    (conclusion c).JTB ↔ c = .barcelona :=
  (from_route_iff _ _ _).trans (Ford.only_h c)

/-- Separate the accepted premise (f) from what makes (h) true.
No premise about knowledge figures in this result. -/
structure Mismatch : Prop where
  premise : Ford.start.JB Ford.evidence Ford.actual
  falsePremise : ¬ Ford.f Ford.actual
  passes : (conclusion .barcelona).JTB
  trueDisjunct : Ford.actual.brown = .barcelona
  noEvidence : ¬ Ford.evidence.Supported Ford.actual (fun w => w.brown = .barcelona)

theorem case_ii : Mismatch := by
  have passes := (only_barcelona .barcelona).mpr rfl
  have rental := Ford.no_ownership .barcelona
  have h : Ford.f Ford.actual ∨ Ford.actual.brown = .barcelona := passes.1
  exact ⟨Ford.adopted _, rental, passes, h.resolve_left rental,
    (Ford.ignorant _ _).1⟩

/-- Gettier supplies the negative knowledge judgment. A later theory
can instead derive it and discharge this hypothesis. -/
theorem insufficient (knows : Ford.City → Prop) (reject : ¬ knows .barcelona) :
    ¬ (∀ c, (conclusion c).JTB → knows c) :=
  fun enough => reject (enough .barcelona case_ii.passes)

/-- One possible discharge. Count every world with the same visible
evidence. The earlier library also studies narrower alternatives. -/
theorem same_evidence :
    ¬ (∀ c, (conclusion c).JTB → Ford.evidence.Knows Ford.actual (Ford.disj c)) :=
  insufficient _ Ford.case_ii.unknown

end Philosophy.Epistemology.Knowledge.Gettier
