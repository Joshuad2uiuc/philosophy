module

public import Philosophy.Examples.Paradox

/-!
# Quantifiers in LP and first-degree entailment

Priest, *The Logic of Paradox* (1979), §III, pp. 224–225, gives the
universal clause and defines the existential by duality. Omori and
Wansing, *40 years of FDE* (2017), §6.1, Definitions 35–36, give the two
signs for each quantifier in Dunn semantics. The SEP entry *Paraconsistent
Logic*, §§2.3.2 and 3.6, motivates the Russell problem and the comparison
of LP with FDE. We use finite nonempty domains, variables and binary
predicates. No equality, function symbols or comprehension scheme is assumed.

The carrier is listed to compute both signs without assuming decidability
of arbitrary quantified propositions. The four sign lemmas quantify over
the carrier itself, so repeats and enumeration order do not matter.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.QuantifiedLP
open Philosophy.Logic.Bilateral

structure Domain (D : Type) where
  points : List D
  inhabited : Nonempty D
  covers : ∀ x, x ∈ points

variable {D R : Type} {n : Nat}

def every (d : Domain D) (f : D → Evidence) : Evidence :=
  ⟨d.points.all (fun x => (f x).positive), d.points.any (fun x => (f x).negative)⟩

def someOf (d : Domain D) (f : D → Evidence) : Evidence :=
  ⟨d.points.any (fun x => (f x).positive), d.points.all (fun x => (f x).negative)⟩

@[simp] theorem every_yes (d : Domain D) (f : D → Evidence) :
    (every d f).positive = true ↔ ∀ x, (f x).positive = true := by
  simp [every, d.covers]

@[simp] theorem every_no (d : Domain D) (f : D → Evidence) :
    (every d f).negative = true ↔ ∃ x, (f x).negative = true := by
  simp [every, d.covers]

@[simp] theorem some_yes (d : Domain D) (f : D → Evidence) :
    (someOf d f).positive = true ↔ ∃ x, (f x).positive = true := by
  simp [someOf, d.covers]

@[simp] theorem some_no (d : Domain D) (f : D → Evidence) :
    (someOf d f).negative = true ↔ ∀ x, (f x).negative = true := by
  simp [someOf, d.covers]

theorem duality (d : Domain D) (f : D → Evidence) :
    someOf d f = (every d (fun x => (f x).neg)).neg := rfl

/-- A family that never lacks both signs remains gap-free under either
quantifier. Inspecting a single Boolean suffices in each proof. -/
theorem every_lp (d : Domain D) (f : D → Evidence) (h : Admissible LP f) :
    LP (every d f) := by
  by_cases neg : (every d f).negative = true
  · exact .inr neg
  exact .inl ((every_yes ..).mpr fun x =>
    (h x).resolve_right fun nx => neg ((every_no ..).mpr ⟨x, nx⟩))

theorem some_lp (d : Domain D) (f : D → Evidence) (h : Admissible LP f) :
    LP (someOf d f) :=
  Or.symm (every_lp d (fun x => (f x).neg) (fun x => Or.symm (h x)))

/-- Slot zero denotes the latest bound variable. A formula at zero
free slots is a sentence. Unary predicates can use a repeated slot. -/
inductive Form (R : Type) : Nat → Type where
  | rel {n : Nat} (r : R) (i j : Fin n) : Form R n
  | neg {n : Nat} (a : Form R n) : Form R n
  | conj {n : Nat} (a b : Form R n) : Form R n
  | disj {n : Nat} (a b : Form R n) : Form R n
  | all {n : Nat} (a : Form R (n+1)) : Form R n
  | ex {n : Nat} (a : Form R (n+1)) : Form R n

structure Model (R D : Type) where
  domain : Domain D
  table : R → D → D → Evidence

def Permits (rule : Evidence → Prop) (m : Model R D) :=
  ∀ r x y, rule (m.table r x y)

def push (x : D) (s : Fin n → D) : Fin (n+1) → D := Fin.cases x s

def value (m : Model R D) : {n : Nat} → Form R n → (Fin n → D) → Evidence
  | _, .rel r i j, s => m.table r (s i) (s j)
  | _, .neg a, s => (value m a s).neg
  | _, .conj a b, s => (value m a s).conj (value m b s)
  | _, .disj a b, s => (value m a s).disj (value m b s)
  | _, .all a, s => every m.domain (fun x => value m a (push x s))
  | _, .ex a, s => someOf m.domain (fun x => value m a (push x s))

def accepts (m : Model R D) (p : Form R 0) := (value m p Fin.elim0).positive = true

/-- Positive support is preserved across all admissible finite models. -/
def Follows (rule : Evidence → Prop) (Γ : Form R 0 → Prop) (q : Form R 0) :=
  ∀ {D : Type} (m : Model R D), Permits rule m → (∀ p, Γ p → accepts m p) → accepts m q

theorem no_gaps {m : Model R D} (ok : Permits LP m) (p : Form R n) (s : Fin n → D) :
    LP (value m p s) := by
  induction p with
  | rel r i j => exact ok r (s i) (s j)
  | neg a h => exact Or.symm (h s)
  | all a h => exact every_lp _ _ (fun x => h (push x s))
  | ex a h => exact some_lp _ _ (fun x => h (push x s))
  | conj a b ha hb =>
    have x := ha s
    have y := hb s
    simp only [LP, value, Evidence.conj, Bool.and_eq_true, Bool.or_eq_true] at *
    rcases x with t | f
    · exact y.elim (fun u => .inl ⟨t, u⟩) (fun u => .inr (.inr u))
    · exact .inr (.inl f)
  | disj a b ha hb =>
    have x := ha s
    have y := hb s
    simp only [LP, value, Evidence.disj, Bool.and_eq_true, Bool.or_eq_true] at *
    rcases x with t | f
    · exact .inl (.inl t)
    · exact y.elim (fun u => .inl (.inr u)) (fun u => .inr ⟨f, u⟩)

/-- A contradiction about existence requires a contradictory witness
and negative support for every instance. This also works in FDE. -/
theorem existential_clash (m : Model R D) (p : Form R 1) :
    (accepts m p.ex ∧ accepts m p.ex.neg) ↔
    (accepts m (p.conj p.neg).ex ∧ accepts m p.neg.all) := by
  simp only [accepts, value, some_yes, Evidence.neg, some_no, Evidence.conj,
    Bool.and_eq_true, every_yes]
  exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨⟨x, hx, h x⟩, h⟩, fun ⟨⟨x, hx, _⟩, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem common_witness (rule : Evidence → Prop) (p : Form R 1) :
    Follows rule (fun q => q = p.ex ∨ q = p.ex.neg) (p.conj p.neg).ex := by
  intro D m _ h
  exact ((existential_clash m p).mp ⟨h _ (.inl rfl), h _ (.inr rfl)⟩).1

def two : Domain Bool :=
  ⟨[false, true], ⟨false⟩, by intro b; cases b <;> simp⟩

namespace Inspections

/-- P(x) says that sample x passed. -/
abbrev pass : Form Unit 1 := .rel () 0 0
def split : Model Unit Bool := ⟨two, fun _ x _ => .ofBool x⟩
def contested : Model Unit Bool :=
  ⟨two, fun _ x _ => if x then .glut else .falseOnly⟩

/-- In the first lab report one sample passed and the other failed. In
the second the passing sample also has negative support. -/
theorem witnesses :
    Permits Bivalent split ∧ accepts split pass.ex ∧ accepts split pass.neg.ex ∧
    ¬accepts split (pass.conj pass.neg).ex ∧
    Permits LP contested ∧ accepts contested pass.ex ∧ accepts contested pass.ex.neg ∧
    accepts contested (pass.conj pass.neg).ex := by
  have lp : Permits LP contested := fun _ x _ => by cases x <;> exact .inr rfl
  exact ⟨fun _ _ _ => rfl, rfl, rfl, Bool.false_ne_true, lp, rfl, rfl,
    common_witness LP pass contested lp (by rintro _ (rfl | rfl) <;> rfl)⟩

/-- Everyone either passed or did not pass precisely when no individual
result lacks both signs. This is positive support, which permits conflict. -/
theorem complete_iff (m : Model Unit D) :
    accepts m (pass.disj pass.neg).all ↔ ∀ x, LP (m.table () x x) := by
  change (every m.domain (fun x => (m.table () x x).disj (m.table () x x).neg)).positive = true ↔ _
  simp [Evidence.disj, Evidence.neg, LP]

theorem lp_complete : Follows LP (fun _ => False) (pass.disj pass.neg).all := by
  intro D m ok _
  exact (complete_iff m).mpr (fun x => ok () x x)

/-- A third sample has a missing result or conflicting results. -/
def third (status : Evidence) : Model Unit (Option Bool) :=
  ⟨⟨[some true, some false, none], ⟨none⟩, by
    rintro (_ | b)
    · simp
    · cases b <;> simp⟩,
   fun _ x _ => match x with
    | some b => .ofBool b
    | none => status⟩

/-- The first two samples determine the full values of both quantified
reports. They cannot reveal whether the third record is missing. -/
theorem hidden :
    (∀ e, value (third e) pass.ex Fin.elim0 = .trueOnly ∧
      value (third e) pass.all Fin.elim0 = .falseOnly) ∧
    ¬Follows FDE (fun _ => False) (pass.disj pass.neg).all ∧
    ¬accepts (third .gap) (pass.disj pass.neg).all ∧
    Permits LP (third .glut) ∧ accepts (third .glut) (pass.disj pass.neg).all ∧
    accepts (third .glut) (pass.conj pass.neg).ex := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, Bool.false_ne_true, ?_, rfl, rfl⟩
  · exact fun h => Bool.false_ne_true (h (third .gap) (fun _ _ _ => trivial)
      (fun _ impossible => impossible.elim))
  · rintro _ (_ | b) _
    · exact .inl rfl
    · cases b
      · exact .inr rfl
      · exact .inl rfl

end Inspections

namespace Membership
open Philosophy.Examples.Paradox.Russell

/-- Material equivalence (¬a ∨ b) ∧ (¬b ∨ a) is weaker than equality
of the two signs. In particular a glut can satisfy it with either value. -/
def iffMaterial (a b : Form Unit n) :=
  (a.neg.disj b).conj (b.neg.disj a)

/-- ∃r ∀x (x ∈ r ↔ ¬(x ∈ x)). Under both binders slot 1 is r. -/
abbrev test : Form Unit 2 := iffMaterial (.rel () 0 1) (.neg (.rel () 0 0))
abbrev claim : Form Unit 0 := test.all.ex
abbrev self : Form Unit 1 := .rel () 0 0

/-- At x = r, the positive sign requires both signs of self-membership.
The negative sign requires only one. -/
theorem signs (m : Model Unit D) (r : D) :
    let e := m.table () r r
    let diagonal := value m test (push r (push r Fin.elim0))
    (diagonal.positive = true ↔ e.positive = true ∧ e.negative = true) ∧
    (diagonal.negative = true ↔ LP e) := by
  intro e diagonal
  change (((e.neg.disj e.neg).conj (e.neg.neg.disj e)).positive = true ↔ _) ∧
    (((e.neg.disj e.neg).conj (e.neg.neg.disj e)).negative = true ↔ _)
  simp [Evidence.conj, Evidence.disj, Evidence.neg, LP, and_comm]

/-- Even in FDE the positive claim requires a contradictory self-member. -/
theorem self_member (rule : Evidence → Prop) :
    Follows rule (fun p => p = claim) (self.conj self.neg).ex := by
  intro D m _ h
  obtain ⟨r, w⟩ := (some_yes ..).mp (h _ rfl)
  apply (some_yes ..).mpr
  refine ⟨r, ?_⟩
  simp only [value, Evidence.conj, Bool.and_eq_true, Evidence.neg]
  exact (signs m r).1.mp ((every_yes ..).mp w r)

/-- LP guarantees a negative instance for each candidate, hence negative
support for the existential claim itself. This can fail in FDE. -/
theorem denial : Follows LP (fun _ => False) claim.neg := by
  intro D m ok _
  apply (some_no ..).mpr
  intro r
  exact (every_no ..).mpr ⟨r, (signs m r).2.mpr (ok () r r)⟩

def interpret (d : Domain D) (v : D × D → Evidence) : Model Unit D :=
  ⟨d, fun _ x y => v (x, y)⟩

/-- An exact Russell column suffices in LP. If gaps are allowed, even
equating a gap with itself need not support a material biconditional. -/
theorem exact_column (d : Domain D) {v : D × D → Evidence} {r : D}
    (ok : Admissible LP v) (column : Clause v r) :
    accepts (interpret d v) claim ∧ accepts (interpret d v) claim.neg := by
  refine ⟨?_, denial (interpret d v) (fun _ x y => ok (x, y)) (fun _ h => h.elim)⟩
  apply (some_yes ..).mpr
  refine ⟨r, (every_yes ..).mpr ?_⟩
  intro x
  change (((v (x, r)).neg.disj (v (x, x)).neg).conj
    ((v (x, x)).neg.neg.disj (v (x, r)))).positive = true
  rw [column x, Evidence.neg_neg]
  simpa only [Evidence.conj, Evidence.disj, Bool.and_eq_true, Bool.or_eq_true, Evidence.neg,
    and_self, LP] using ok (x, x)

/-- The older Russell model really satisfies the stronger semantic equation. -/
def original : Domain Object :=
  ⟨[.empty, .loop, .russell], ⟨.empty⟩, by intro x; cases x <;> simp⟩

def loose : Bool × Bool → Evidence
  | (false, false) => .trueOnly
  | (_, true) => .glut
  | _ => .falseOnly

/-- The two LP models agree on the value of the quantified sentence.
In the second model neither candidate satisfies Russell's full equation,
even though the material claim has positive support. -/
theorem material_limit :
    Permits LP (interpret original membership) ∧
    Clause membership .russell ∧
    value (interpret original membership) claim Fin.elim0 = .glut ∧
    ¬accepts (interpret original membership) self.all ∧
    Permits LP (interpret two loose) ∧
    value (interpret two loose) claim Fin.elim0 = .glut ∧
    (¬∃ r, Clause loose r) ∧
    ¬Follows FDE (fun _ => False) claim.neg := by
  refine ⟨fun _ x y => model.1 (x, y), model.2, rfl, Bool.false_ne_true, ?_, rfl, ?_, ?_⟩
  · rintro ⟨⟩ x y
    cases x <;> cases y <;> unfold LP <;> decide
  · rintro ⟨r, h⟩
    cases r <;> exact Bool.false_ne_true (congrArg Evidence.positive (h false).symm)
  · let gaps : Model Unit Bool := interpret two (fun _ => .gap)
    exact fun h => Bool.false_ne_true (h gaps (fun _ _ _ => trivial)
      (fun _ impossible => impossible.elim))

end Membership
end Philosophy.Logic.Studies.QuantifiedLP
end
