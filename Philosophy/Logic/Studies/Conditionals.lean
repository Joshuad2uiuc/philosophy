module

public import Std

@[expose] public section
namespace Philosophy.Logic.Studies.Conditionals

/-!
# Strict conditionals, selection and the limit assumption

Paul Egré and Hans Rott, *The Logic of Conditionals*, SEP
[§3.1](https://plato.stanford.edu/entries/logic-conditionals/#StriCond),
[§3.2.1](https://plato.stanford.edu/entries/logic-conditionals/#MainSema) and
[§3.2.2](https://plato.stanford.edu/entries/logic-conditionals/#FramCorrProp).

Fix the evaluation world. Let W range over the relevant alternatives, including
the actual world in centered examples. Varying the antecedent can change which
alternatives are selected. We work with the extensions of propositions.
-/

variable {W : Type}

abbrev Selection (W : Type) := (W → Prop) → W → Prop

def strict (a b : W → Prop) := ∀ v, a v → b v
def would (f : Selection W) (a b : W → Prop) := ∀ v, f a v → b v

theorem strengthen_strict {a b c : W → Prop} (h : strict a b) :
    strict (fun v => a v ∧ c v) b := fun v hv => h v hv.1

/-- At an actual antecedent, agreement for *every* consequent characterizes
selection of the actual world alone. Compare Stalnaker (1968), condition 3. -/
theorem centered_iff (f : Selection W) (actual : W) :
    (∀ a : W → Prop, a actual → ∀ b, would f a b ↔ b actual) ↔
    ∀ a : W → Prop, a actual → ∀ v, f a v ↔ v = actual := by
  constructor
  · intro h a ha v
    constructor
    · exact (h a ha (fun u => u = actual)).mpr rfl v
    · rintro rfl
      exact (h a ha (f a)).mp (fun _ hv => hv)
  · intro h a ha b
    refine ⟨fun hb => hb actual ((h a ha actual).mpr rfl), ?_⟩
    intro hb v hv
    exact ((h a ha v).mp hv).symm ▸ hb

/-- Table 5, conditional excluded middle. The forward argument probes
the selected set with a singleton. The reverse uses classical bivalence. -/
theorem excluded_middle_iff (f : Selection W) (a : W → Prop) :
    (∀ b, would f a b ∨ would f a (fun v => ¬ b v)) ↔
    ∀ x y, f a x → f a y → x = y := by
  constructor
  · intro all x y hx hy
    rcases all (fun z => x = z) with yes | no
    · exact yes y hy
    · exact (no x hx rfl).elim
  · intro unique b
    rcases Classical.em (∃ x, f a x ∧ b x) with ⟨x,hx,bx⟩ | none
    · exact Or.inl fun y hy => unique x y hx hy ▸ bx
    · exact Or.inr fun y hy byValue => none ⟨y,hy,byValue⟩

/-- Read r u v as u being strictly closer to the base than v. -/
def closest (r : W → W → Prop) : Selection W :=
  fun a v => a v ∧ ∀ u, a u → ¬ r u v

def center (r : W → W → Prop) (actual : W) :=
  (∀ u, ¬ r u actual) ∧ ∀ v, v ≠ actual → r actual v

theorem at_center {r : W → W → Prop} {actual : W} [DecidableEq W]
    (h : center r actual) {a : W → Prop} (ha : a actual) (b : W → Prop) :
    would (closest r) a b ↔ b actual := by
  refine (centered_iff (closest r) actual).mpr ?_ a ha b
  intro p hp v
  constructor
  · intro hv
    by_cases e : v = actual
    · exact e
    · exact (hv.2 actual hp (h.2 v e)).elim
  · rintro rfl
    exact ⟨hp,fun u _ => h.1 u⟩

/-- Both selection by minima and the more general ordering clause below
are vacuously true if there are no antecedent worlds. -/
theorem impossible (r : W → W → Prop) (b : W → Prop) :
    would (closest r) (fun _ => False) b :=
  fun _ hv => hv.1.elim

namespace Switch

/- 0 is the actual unpressed switch. At 1 the switch is pressed with
power, and at 2 it is pressed during an outage. All three worlds are
eligible before we compare them. Deriving eligibility via R(w) in SEP
§3.2.1 would exclude 2 under `nearer` and both 1 and 2 under `tied`,
since those worlds outrank no other world in the respective orders. -/
def pressed (v : Fin 3) := v.val ≠ 0
def lit (v : Fin 3) := v.val = 1
def outage (v : Fin 3) := v.val = 2

def nearer (u v : Fin 3) := u.val < v.val
def tied (u v : Fin 3) := u.val = 0 ∧ v.val ≠ 0

/-- Both comparisons keep the base strictly first. The second removes
only the preference for a powered press over a press in an outage. -/
theorem tie_break :
    center nearer 0 ∧ center tied 0 ∧
    (∀ b, would (closest nearer) pressed b ∨ would (closest nearer) pressed (fun v => ¬ b v)) ∧
    ¬ would (closest tied) pressed lit ∧
    ¬ would (closest tied) pressed (fun v => ¬ lit v) := by
  refine ⟨?_,?_,(excluded_middle_iff _ _).mpr ?_,?_⟩
  all_goals simp only [center, would, closest, pressed, lit, nearer, tied]
  all_goals decide

/-- Strengthening a possible antecedent changes its nearest witness.
Use `strengthen_strict` on the very same space for the contrast. -/
theorem blackout :
    would (closest nearer) pressed lit ∧
    closest nearer pressed 1 ∧ closest nearer (fun v => pressed v ∧ outage v) 2 ∧
    ¬ would (closest nearer) (fun v => pressed v ∧ outage v) lit ∧
    ¬ strict pressed lit := by
  simp only [would, closest, strict, nearer, pressed, lit, outage]
  decide

end Switch

/-- Reflexive closure of strict similarity, as in SEP (VSC)-o. -/
def noFarther (r : W → W → Prop) (u v : W) := u = v ∨ r u v

def limit (r : W → W → Prop) (a : W → Prop) :=
  ∀ v, a v → ∃ u, closest r a u ∧ noFarther r u v

/-- Each antecedent world admits a cutoff no farther than itself. At the
cutoff and at every strictly closer antecedent world, b must hold. -/
def eventual (r : W → W → Prop) (a b : W → Prop) :=
  ∀ v, a v → ∃ u, a u ∧ noFarther r u v ∧
    ∀ z, a z → noFarther r z u → b z

theorem eventual_at_closest {r : W → W → Prop} {a b : W → Prop}
    (h : eventual r a b) : would (closest r) a b := by
  intro v hv
  obtain ⟨u,hu,le,all⟩ := h v hv.1
  rcases le with rfl | lt
  · exact all _ hu (Or.inl rfl)
  · exact (hv.2 _ hu lt).elim

/-- For a fixed antecedent, the limit condition is exact for agreement
on *all* consequents. In the forward proof let the consequent itself
pick out the minimal antecedent worlds. -/
theorem agreement_iff_limit (r : W → W → Prop) (a : W → Prop) :
    (∀ b, would (closest r) a b ↔ eventual r a b) ↔ limit r a := by
  constructor
  · intro all v hv
    obtain ⟨u,hu,le,below⟩ := (all (closest r a)).mp (fun _ h => h) v hv
    exact ⟨u,below u hu (Or.inl rfl),le⟩
  · intro smooth b
    refine ⟨?_,eventual_at_closest⟩
    intro h v hv
    obtain ⟨u,hu,le⟩ := smooth v hv
    refine ⟨u,hu.1,le,?_⟩
    rintro z hz (rfl | lt)
    · exact h _ hu
    · exact (hu.2 _ hz lt).elim

namespace Length

/- A discrete version of Lewis's line (Counterfactuals, §1.4). World 0
has the actual length. Positive n codes an excess of 1/n. -/
def longer (n : Nat) := 0 < n
def nearer (m n : Nat) := 0 < n ∧ (m = 0 ∨ n < m)

theorem order :
    center nearer 0 ∧ (∀ n, ¬ nearer n n) ∧
    ∀ x y z, nearer x y → nearer y z → nearer x z := by
  unfold center nearer
  constructor
  · exact ⟨fun _ h => Nat.lt_irrefl _ h.1, fun _ h => ⟨Nat.pos_of_ne_zero h,Or.inl rfl⟩⟩
  constructor
  · intro n h
    omega
  · intro x y z h g
    omega

theorem no_minimum (n : Nat) : ¬ closest nearer longer n :=
  fun h => h.2 (n+1) (Nat.zero_lt_succ n) ⟨h.1,Or.inr (Nat.lt_succ_self n)⟩

/-- Even a possible antecedent can have no nearest case. Only the
minimum-only test accepts the absurd consequent here. -/
theorem shrinking_excess :
    (∃ n, longer n) ∧ ¬ limit nearer longer ∧
    would (closest nearer) longer (fun _ => False) ∧
    ¬ eventual nearer longer (fun _ => False) := by
  have first : longer 1 := Nat.zero_lt_succ 0
  refine ⟨⟨1,first⟩,?_,fun n h => no_minimum n h,?_⟩
  · intro h
    obtain ⟨u,hu,_⟩ := h 1 first
    exact no_minimum u hu
  · intro h
    obtain ⟨u,hu,_,below⟩ := h 1 first
    exact below u hu (Or.inl rfl)

end Length

end Philosophy.Logic.Studies.Conditionals
