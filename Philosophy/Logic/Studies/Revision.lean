module

public import Std

/-!
# One-step revision by ranked worlds

Sven Ove Hansson, *Logic of Belief Revision*, §§3–4 (SEP), presents the
AGM postulates and Adam Grove's construction by spheres. Katsuno and
Mendelzon (1989, Theorem 3.1) describe revision by minimal models.

We fix a natural-number ranking. Its sublevel sets give nested spheres.
The prior admits all worlds of least rank. After accepting an input,
we retain all worlds of least rank satisfying that input. Beliefs hold
throughout the surviving set. This is a construction for one prior.
It supplies neither a representation theorem nor a policy for changing
the ranking after learning something.
-/

@[expose] public section

namespace Philosophy.Logic.Studies.Revision

universe u

abbrev Region (W : Type u) := W → Prop
abbrev Rank (W : Type u) := W → Nat

variable {W : Type u}

def Believes (state p : Region W) : Prop := ∀ w, state w → p w

def revise (r : Rank W) (p : Region W) : Region W :=
  fun w => p w ∧ ∀ v, p v → r w ≤ r v

def prior (r : Rank W) : Region W := revise r (fun _ => True)

def expand (state p : Region W) : Region W := fun w => state w ∧ p w

theorem success (r : Rank W) (p : Region W) : Believes (revise r p) p :=
  fun _ hw => hw.1

/-- Consistent input always leaves a world. The domain may be infinite.
We use excluded middle here to ask whether a better witness exists. -/
theorem consistent (r : Rank W) {p : Region W} (possible : ∃ w, p w) :
    ∃ w, revise r p w := by
  classical
  obtain ⟨w, hw⟩ := possible
  suffices ∀ n, ∀ v, p v → r v = n → ∃ x, revise r p x from this _ w hw rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v hv eq
    by_cases better : ∃ x, p x ∧ r x < n
    · obtain ⟨x, hx, lt⟩ := better
      exact ih _ lt x hx rfl
    · exact ⟨v, hv, fun x hx => eq ▸ Nat.le_of_not_lt (fun lt => better ⟨x, hx, lt⟩)⟩

/-- Extensionality at a fixed ranking. -/
theorem extensional (r : Rank W) {p q : Region W} (same : ∀ w, p w ↔ q w) (w : W) :
    revise r p w ↔ revise r q w := by
  simp only [revise, same]

/-- Every best p-world that survives the extra constraint q is best
among worlds satisfying both. On belief sets this gives superexpansion. -/
theorem retain (r : Rank W) {p q : Region W} {w : W}
    (survives : expand (revise r p) q w) : revise r (expand p q) w :=
  ⟨⟨survives.1.1, survives.2⟩, fun v hv => survives.1.2 v hv.1⟩

/-- If at least one best p-world satisfies q then no worse world
enters when we revise by the conjunction. -/
theorem compatible_refinement (r : Rank W) {p q : Region W}
    (possible : ∃ w, expand (revise r p) q w) (w : W) :
    revise r (expand p q) w ↔ expand (revise r p) q w := by
  obtain ⟨v, ⟨hp, least⟩, hq⟩ := possible
  refine ⟨?_, retain r⟩
  rintro ⟨⟨a, b⟩, h⟩
  exact ⟨⟨a, fun x hx => Nat.le_trans (h v ⟨hp, hq⟩) (least x hx)⟩, b⟩

/-- In particular, compatible information simply filters the prior worlds. -/
theorem compatible (r : Rank W) {p : Region W}
    (possible : ∃ w, expand (prior r) p w) (w : W) :
    revise r p w ↔ expand (prior r) p w := by
  have h := compatible_refinement r (p := fun _ => True) (q := p) possible w
  exact (extensional r (p := p) (q := expand (fun _ => True) p)
    (fun _ => by simp [expand]) w).trans h

namespace Lamp

/-- Our example has two possible faults, either of which darkens the lamp.
The first coordinate records a blown fuse and the second a broken bulb. -/
abbrev World := Bool × Bool
def fuse : Region World := fun w => w.1 = true
def bulb : Region World := fun w => w.2 = true
def dark : Region World := fun w => fuse w ∨ bulb w

/-- A penalty for each fault, with no interaction term. -/
def cost (f b : Nat) : Rank World :=
  fun w => (if w.1 then f else 0) + (if w.2 then b else 0)

theorem clear_prior {f b : Nat} (hf : 0 < f) (hb : 0 < b) (w : World) :
    prior (cost f b) w ↔ w = (false, false) := by
  constructor
  · intro h
    have zero := h.2 (false, false) trivial
    rcases w with ⟨_ | _, _ | _⟩ <;> simp [cost] at zero ⊢ <;> omega
  · rintro rfl
    exact ⟨trivial, fun _ _ => Nat.zero_le _⟩

/-- A report of darkness contradicts the prior. Equal costs give two
single-fault explanations. Neither individual fault becomes a belief. -/
theorem tied_faults :
    (¬∃ w, expand (prior (cost 1 1)) dark w) ∧
    (∀ w, revise (cost 1 1) dark w ↔ w = (true, false) ∨ w = (false, true)) ∧
    Believes (revise (cost 1 1) dark) dark ∧
    ¬Believes (revise (cost 1 1) dark) fuse ∧ ¬Believes (revise (cost 1 1) dark) bulb := by
  unfold Believes expand prior revise dark bulb fuse
  simp only [World, Prod.forall, Prod.exists]
  decide

/-- We learn simultaneously that the lamp is dark and the fuse is intact.
Since an intact fuse is compatible with the tied explanations, the joint
revision keeps exactly the surviving explanation. -/
theorem working_fuse (w : World) :
    revise (cost 1 1) (expand dark (fun v => ¬fuse v)) w ↔ w = (false, true) := by
  let intact : Region World := fun v => ¬fuse v
  have possible : ∃ v, expand (revise (cost 1 1) dark) intact v :=
    ⟨(false, true), (tied_faults.2.1 _).mpr (.inr rfl), Bool.false_ne_true⟩
  rw [compatible_refinement _ possible, expand, tied_faults.2.1]
  rcases w with ⟨_ | _, _ | _⟩ <;> simp [intact, fuse]

/-- What exactly would license belief in the fuse explanation?
The order of the two costs decides this even though the prior is fixed. -/
theorem fuse_iff_cheaper {f b : Nat} (hf : 0 < f) (hb : 0 < b) :
    (∀ w, prior (cost f b) w ↔ w = (false, false)) ∧
      (Believes (revise (cost f b) dark) fuse ↔ f < b) := by
  refine ⟨clear_prior hf hb, ?_, ?_⟩
  · intro belief
    apply Nat.lt_of_not_ge
    intro le
    have min : revise (cost f b) dark (false, true) := by
      refine ⟨Or.inr rfl, ?_⟩
      rintro ⟨_ | _, _ | _⟩ h <;> simp [cost, dark, fuse, bulb] at h ⊢ <;> omega
    exact Bool.false_ne_true (belief _ min)
  · intro lt w hw
    have upper := hw.2 (true, false) (Or.inl rfl)
    have isDark := hw.1
    rcases w with ⟨_ | _, _ | _⟩ <;> simp [cost, dark, fuse, bulb] at upper isDark ⊢ <;> omega

/-- One observation, unchanged beliefs and opposite conclusions.
The two rankings agree on all prior worlds. -/
theorem competing_diagnoses :
    (∀ w, prior (cost 1 2) w ↔ prior (cost 2 1) w) ∧
    Believes (revise (cost 1 2) dark) fuse ∧
    Believes (revise (cost 2 1) dark) (fun w => ¬ fuse w) ∧
    (∃ w, revise (cost 1 2) dark w) ∧ (∃ w, revise (cost 2 1) dark w) := by
  unfold Believes prior revise dark bulb fuse
  simp only [World, Prod.forall, Prod.exists]
  decide

end Lamp
end Philosophy.Logic.Studies.Revision
end
