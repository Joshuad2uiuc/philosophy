module

public import Philosophy.Logic.Bilateral.Consequence

/-!
# Minimally inconsistent LP

Graham Priest, *In Contradiction*, 2nd ed. (2006), §§16.4–16.5.
Keep the propositional LP truth conditions. Among the LP models of
the actual premises, discard a model if another has a proper subset
of its glut atoms. Neither total number of gluts nor agreement on
the consistent atoms enters Priest's comparison.

The SEP entry *Paraconsistent Logic* §§3.4 and 3.6 provides context
for nonmonotonicity and ordinary LP. This is a model comparison,
with no claim about when to mark or withdraw lines of a proof.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.MinimalLP
open Philosophy.Logic.Bilateral

universe u
variable {α : Type u}

def Included (v w : α → Evidence) : Prop :=
  ∀ a, v a = .glut → w a = .glut

def Smaller (v w : α → Evidence) : Prop :=
  Included v w ∧ ∃ a, w a = .glut ∧ v a ≠ .glut

structure Minimal (Γ : Premises α) (v : α → Evidence) : Prop where
  model : Models LP Γ v
  minimal : ∀ w, Models LP Γ w → ¬Smaller w v

def Consequence (Γ : Premises α) (p : Formula α) : Prop :=
  ∀ v, Minimal Γ v → Holds v p

variable {Γ : Premises α} {p q : Formula α} {v w : α → Evidence}

theorem of_lp (h : Entails LP Γ p) : Consequence Γ p :=
  fun v m => h v m.model

theorem classical_minimal (m : Models Bivalent Γ v) : Minimal Γ v := by
  refine ⟨⟨fun a => ((bivalent_iff _).mp (m.admissible a)).1,m.holds⟩,?_⟩
  rintro _ _ ⟨_,a,g,_⟩
  have k := ((bivalent_iff _).mp (m.admissible a)).2
  rw [g] at k
  exact k ⟨rfl,rfl⟩

/-- A competitor whose glut atoms are all already present cannot remove any. -/
theorem Minimal.reverse (m : Minimal Γ v) (other : Models LP Γ w)
    (sub : Included w v) : Included v w := by
  intro a g
  by_cases h : w a = .glut
  · exact h
  exact (m.minimal w other ⟨sub,a,g,h⟩).elim

theorem glut {e : Evidence} (t : e.positive = true) (f : e.negative = true) :
    e = .glut := by
  cases e
  simp_all [Evidence.glut]

/-- Priest's Fact 3, in the propositional language. A single classical
model competes with every model that has an inconsistent atom. -/
theorem classical_recovery (sat : Satisfiable Bivalent Γ) :
    Consequence Γ p ↔ Entails Bivalent Γ p := by
  refine ⟨fun h x m => h x (classical_minimal m),?_⟩
  obtain ⟨x,m⟩ := sat
  have clean (a : α) : x a ≠ .glut := by
    intro g
    have k := ((bivalent_iff _).mp (m.admissible a)).2
    rw [g] at k
    exact k ⟨rfl,rfl⟩
  intro h y k
  have sub := k.reverse (classical_minimal m).model (fun a g => (clean a g).elim)
  refine h y ⟨?_,k.model.holds⟩
  intro a
  apply (bivalent_iff _).mpr
  refine ⟨k.model.admissible a,?_⟩
  rintro ⟨t,f⟩
  apply clean a
  apply sub a
  exact glut t f

theorem disjunctive_syllogism (sat : Satisfiable Bivalent Γ)
    (either : Γ (p.disj q)) (denial : Γ p.neg) : Consequence Γ q := by
  apply (classical_recovery sat).mpr
  intro x m
  have clean := ((bivalent_iff _).mp (eval_bivalent x p m.admissible)).2
  exact ((holds_disj ..).mp (m.holds _ either)).resolve_left
    (fun yes => clean ⟨yes,m.holds _ denial⟩)

def clash (a : α) : Formula α := .conj (.atom a) (.neg (.atom a))

theorem holds_clash (a : α) : Holds v (clash a) ↔ v a = .glut := by
  rw [clash,holds_conj]
  exact ⟨fun h => glut (e := v a) h.1 h.2,fun h => by simp [eval,h,Evidence.glut]⟩

namespace Reports

/-- Either the sensor or the switch failed. The sensor did not fail. -/
inductive Fault where | sensor | switch | battery
open Fault Formula

def initial : Premises Fault :=
  pair (.disj (.atom sensor) (.atom switch)) (.neg (.atom sensor))

def extend (a : Fault) : Premises Fault :=
  fun f => initial f ∨ f = clash a

def ordinary : Fault → Evidence
  | sensor | battery => .falseOnly
  | switch => .trueOnly

def disputed : Fault → Evidence
  | sensor => .glut
  | switch | battery => .falseOnly

theorem ordinary_model : Models Bivalent initial ordinary := by
  apply models_pair_iff.mpr
  exact ⟨fun a => by cases a <;> rfl,rfl,rfl⟩

theorem disputed_model : Models LP initial disputed := by
  apply models_pair_iff.mpr
  refine ⟨?_,rfl,rfl⟩
  intro a
  cases a <;> first | exact .inl rfl | exact .inr rfl

/-- Unrestricted LP allows both verdicts on the sensor. Since there is
a classical model, that counterexample is discarded by LPm. -/
theorem switch_inference :
    Minimal initial ordinary ∧ Consequence initial (atom switch) ∧
    Countermodel LP initial (atom switch) disputed ∧
    ¬Entails LP initial (atom switch) := by
  have counter : Countermodel LP initial (atom switch) disputed :=
    ⟨disputed_model,Bool.false_ne_true⟩
  exact ⟨classical_minimal ordinary_model,
    disjunctive_syllogism (p := atom sensor) ⟨_,ordinary_model⟩ (.inl rfl) (.inr rfl),
    counter,counter.not_entails⟩

/-- A clash forced by the premises makes a model with just that
inconsistency minimal. -/
theorem one_clash (a : Fault) {x : Fault → Evidence}
    (m : Models LP initial x) (exactly : ∀ i, x i = .glut ↔ i = a) :
    Minimal (extend a) x := by
  refine ⟨⟨m.admissible,?_⟩,?_⟩
  · rintro f (h|rfl)
    · exact m.holds _ h
    exact (holds_clash _).mpr ((exactly a).mpr rfl)
  rintro y h ⟨_,i,g,avoids⟩
  have eq := (exactly i).mp g
  subst i
  exact avoids ((holds_clash a).mp (h.holds _ (.inr rfl)))

/-- Adding a direct conflict about the sensor makes the very same
counterexample minimal. This also rules out explosion. -/
theorem defeated :
    (∀ f, initial f → extend sensor f) ∧ Consequence initial (atom switch) ∧
    Minimal (extend sensor) disputed ∧ ¬Consequence (extend sensor) (atom switch) ∧
    ¬Consequence (pair (atom sensor) (neg (atom sensor))) (atom switch) := by
  have only : ∀ i, disputed i = .glut ↔ i = sensor := by
    intro i
    cases i <;> simp [disputed,Evidence.glut,Evidence.falseOnly]
  have m := one_clash sensor disputed_model only
  refine ⟨fun _ h => .inl h,switch_inference.2.1,m,fun h => Bool.false_ne_true (h _ m),?_⟩
  intro h
  apply Bool.false_ne_true
  apply h disputed
  refine ⟨models_pair_iff.mpr ⟨disputed_model.admissible,rfl,rfl⟩,?_⟩
  rintro y k ⟨_,i,g,avoids⟩
  have e := (only i).mp g
  subst i
  have b := models_pair_iff.mp k
  exact avoids ((holds_clash sensor).mp ((holds_conj ..).mpr b.2))

def remote : Fault → Evidence
  | sensor => .falseOnly
  | switch => .trueOnly
  | battery => .glut

/-- A conflict about the battery instead leaves the inference intact.
This is a classically impossible input with an actual minimal LP model. -/
theorem unrelated :
    Minimal (extend battery) remote ∧ ¬Satisfiable Bivalent (extend battery) ∧
    Consequence (extend battery) (atom switch) := by
  have only : ∀ i, remote i = .glut ↔ i = battery := by
    intro i
    cases i <;> simp [remote,Evidence.glut,Evidence.falseOnly,Evidence.trueOnly]
  have m : Minimal (extend battery) remote := by
    apply one_clash _ _ only
    apply models_pair_iff.mpr
    refine ⟨?_,rfl,rfl⟩
    intro a
    cases a <;> first | exact .inl rfl | exact .inr rfl
  refine ⟨m,?_,?_⟩
  · rintro ⟨x,k⟩
    have g := (holds_clash battery).mp (k.holds _ (.inr rfl))
    have clean := ((bivalent_iff _).mp (k.admissible battery)).2
    rw [g] at clean
    exact clean ⟨rfl,rfl⟩
  intro x k
  have sub : Included remote x := by
    intro i g
    rw [(only i).mp g]
    exact (holds_clash battery).mp (k.model.holds _ (.inr rfl))
  have premise := k.model.holds _ (.inl (.inl rfl))
  apply ((holds_disj ..).mp premise).resolve_left
  intro t
  have g := (holds_clash sensor).mp ((holds_conj ..).mpr
    ⟨t,k.model.holds _ (.inl (.inr rfl))⟩)
  exact Fault.noConfusion ((only sensor).mp (k.reverse m.model sub sensor g))

/-- Both extensions force a contradiction. Only the local one defeats
the original conclusion. Each comparison has a minimal model. -/
theorem location_matters :
    Consequence initial (atom switch) ∧
    (Minimal (extend sensor) disputed ∧ ¬Consequence (extend sensor) (atom switch)) ∧
    (Minimal (extend battery) remote ∧ Consequence (extend battery) (atom switch)) :=
  ⟨switch_inference.2.1,⟨defeated.2.2.1,defeated.2.2.2.1⟩,unrelated.1,unrelated.2.2⟩

/-- At least one group of reports is contradictory. Either the sensor
reports conflict, or both the switch and battery reports conflict. -/
def alternatives : Premises Fault :=
  fun p => p = disj (clash sensor) (conj (clash switch) (clash battery))

def two : Fault → Evidence
  | sensor => .falseOnly
  | switch | battery => .glut

theorem alternative_models {x : Fault → Evidence} :
    Models LP alternatives x ↔ Admissible LP x ∧
      (x sensor = .glut ∨ x switch = .glut ∧ x battery = .glut) := by
  have shapes := holds_disj x (clash sensor) (conj (clash switch) (clash battery))
  rw [holds_conj,holds_clash,holds_clash,holds_clash] at shapes
  refine ⟨fun m => ⟨m.admissible,shapes.mp (m.holds _ rfl)⟩,?_⟩
  rintro ⟨a,h⟩
  refine ⟨a,?_⟩
  rintro _ rfl
  exact shapes.mpr h

/-- A two-glut model survives alongside a one-glut model. Neither
set of inconsistent atoms contains the other. -/
theorem incomparable :
    Minimal alternatives disputed ∧ Minimal alternatives two ∧
    ¬Included disputed two ∧ ¬Included two disputed ∧
    ¬Consequence alternatives (clash sensor) ∧
    ¬Consequence alternatives (clash switch) := by
  have one : Minimal alternatives disputed := by
    refine ⟨alternative_models.mpr ⟨disputed_model.admissible,.inl rfl⟩,?_⟩
    rintro x m ⟨sub,i,g,dropped⟩
    have force := (alternative_models.mp m).2.resolve_right
      (fun h => Bool.false_ne_true (congrArg Evidence.positive (sub switch h.1)))
    cases i
    · exact dropped force
    · exact Bool.false_ne_true (congrArg Evidence.positive g)
    · exact Bool.false_ne_true (congrArg Evidence.positive g)
  have both : Minimal alternatives two := by
    refine ⟨alternative_models.mpr ⟨?_,.inr ⟨rfl,rfl⟩⟩,?_⟩
    · intro a
      cases a <;> exact .inr rfl
    rintro x m ⟨sub,i,g,dropped⟩
    have force := (alternative_models.mp m).2.resolve_left
      (fun h => Bool.false_ne_true (congrArg Evidence.positive (sub sensor h)))
    cases i
    · exact Bool.false_ne_true (congrArg Evidence.positive g)
    · exact dropped force.1
    · exact dropped force.2
  exact ⟨one,both,
    fun h => Bool.false_ne_true (congrArg Evidence.positive (h sensor rfl)),
    fun h => Bool.false_ne_true (congrArg Evidence.positive (h switch rfl)),
    fun h => Bool.false_ne_true (h two both),fun h => Bool.false_ne_true (h disputed one)⟩

end Reports

end Philosophy.Logic.Studies.MinimalLP
end
