module

public import Std

/-!
# Nāgārjuna — The mover moves

If we count two acts of going, do we have to count two walkers?
-/

@[expose] public section
namespace Philosophy.Arguments.Mover

namespace Reconstruction

/- One occasion and respect are fixed. An item can be a route or an agent.
   A report assigns episodes of going to items. -/
variable {Item E A : Type}

def designated (R : Item → E → Prop) (i : Item) : Prop := ∃ e, R i e

def survives (R : Item → E → Prop) (i : Item) (e : E) : Prop :=
  ∃ S : Item → E → Prop, (∀ k f, S k f → R k f) ∧
    (∀ k, ¬ S k e) ∧ designated S i

def independent (R : Item → E → Prop) (i : Item) : Prop :=
  ∃ e, R i e ∧ survives R i e

def repeated (R : Item → E → Prop) (i : Item) : Prop :=
  ∃ e f, R i e ∧ R i f ∧ f ≠ e

def once (R : Item → E → Prop) : Prop :=
  ∀ i e f, R i e → R i f → e = f

theorem deletion {R : Item → E → Prop} {i : Item} {e : E} :
    survives R i e ↔ ∃ f, R i f ∧ f ≠ e := by
  constructor
  · rintro ⟨S, sub, lost, f, hs⟩
    exact ⟨f, sub i f hs, fun eq => lost i (eq ▸ hs)⟩
  · rintro ⟨f, h, ne⟩
    exact ⟨fun k g => R k g ∧ g ≠ e, fun _ _ q => q.1,
      fun _ q => q.2 rfl, f, h, ne⟩

theorem doubling {R : Item → E → Prop} {i : Item} :
    independent R i ↔ repeated R i := by
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨f, hf, ne⟩ := deletion.mp h
    exact ⟨e, f, he, hf, ne⟩
  · rintro ⟨e, f, he, hf, ne⟩
    exact ⟨e, he, deletion.mpr ⟨f, hf, ne⟩⟩

theorem exact_obstruction (R : Item → E → Prop) :
    (∀ i, ¬ independent R i) ↔ once R := by
  constructor
  · intro banned i e f he hf
    exact Classical.byContradiction fun ne =>
      banned i (doubling.mpr ⟨f, e, hf, he, ne⟩)
  · intro one i claim
    obtain ⟨e, f, he, hf, ne⟩ := doubling.mp claim
    exact ne (one i f e hf he)

/- An ordinary attributive use can reuse the evidence for the name. -/
def ordinary (R : Item → E → Prop) (i : Item) : Prop :=
  ∃ e, designated R i ∧ R i e

theorem reuse {R : Item → E → Prop} {i : Item} :
    ordinary R i ↔ designated R i := by
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · rintro ⟨e, he⟩
    exact ⟨e, ⟨e, he⟩, he⟩

/- The dependence of episodes on agents does not say how agents are counted. -/
def attended (route : Item → E → Prop) (acts : A → E → Prop) : Prop :=
  ∀ i e, route i e → ∃ a, acts a e

def pairOn (route : Item → E → Prop) (acts : A → E → Prop) (i : Item) : Prop :=
  ∃ e f a b, route i e ∧ route i f ∧ acts a e ∧ acts b f ∧ e ≠ f ∧ a ≠ b

theorem two_agents {route : Item → E → Prop} {acts : A → E → Prop}
    (cover : attended route acts) (unit : once acts) (i : Item) :
    independent route i ↔ pairOn route acts i := by
  constructor
  · intro h
    obtain ⟨e, f, he, hf, ne⟩ := doubling.mp h
    obtain ⟨a, ha⟩ := cover i e he
    obtain ⟨b, hb⟩ := cover i f hf
    refine ⟨e, f, a, b, he, hf, ha, hb, Ne.symm ne, ?_⟩
    rintro rfl
    exact ne (unit a f e hb ha)
  · rintro ⟨e, f, _, _, he, hf, _, _, ne, _⟩
    exact doubling.mpr ⟨e, f, he, hf, Ne.symm ne⟩

/-- If each attributed episode has at most one actor, lifting the count on
    *all* possible routes already commits us to one episode per actor. -/
theorem counting_exact {acts : A → E → Prop}
    (unique : ∀ e a b, acts a e → acts b e → a = b) :
    (∀ route : Unit → E → Prop, attended route acts →
      independent route () → pairOn route acts ()) ↔ once acts := by
  constructor
  · intro lift a e f he hf
    apply Classical.byContradiction
    intro ne
    let route : Unit → E → Prop := fun _ k => acts a k
    have cover : attended route acts := fun _ _ hk => ⟨a, hk⟩
    have h : independent route () := doubling.mpr ⟨f, e, hf, he, ne⟩
    obtain ⟨s, t, b, c, bs, ct, hs, ht, _, diff⟩ := lift route cover h
    exact diff ((unique s b a hs bs).trans (unique t a c ct ht))
  · intro unit _ cover
    exact (two_agents cover unit ()).mp

theorem shared_episode :
    let team : Bool → Bool → Prop := fun _ _ => True
    ¬ once team ∧
      ∀ route : Unit → Bool → Prop, attended route team →
        independent route () → pairOn route team () := by
  constructor
  · intro unit
    cases unit true true false trivial trivial
  · intro route _ h
    obtain ⟨e, f, he, hf, ne⟩ := doubling.mp h
    exact ⟨f, e, true, false, hf, he, trivial, trivial, ne, by decide⟩

/- Requiring every predication to be preceded by another grounding
   episode is stronger than requiring independent support once. -/
def prior (R : Item → E → Prop) (before : E → E → Prop) (i : Item) (e : E) : Prop :=
  R i e ∧ ∃ f, R i f ∧ before f e

theorem first_cannot_be_prior {R : Item → E → Prop} {before : E → E → Prop}
    (wf : WellFounded before) {i : Item} (named : designated R i) :
    ∃ e, R i e ∧ ¬ prior R before i e := by
  obtain ⟨e, he⟩ := named
  induction e using wf.induction with
  | h e ih =>
    by_cases h : prior R before i e
    · obtain ⟨f, hf, earlier⟩ := h.2
      exact ih f earlier hf
    · exact ⟨e, he, h⟩

/- Two records of movement on one path, one clock interval. -/
def path (_ : Unit) (_ : Bool) : Prop := True
def oneWalker (_ : Unit) (_ : Bool) : Prop := True
def separateWalkers (a e : Bool) : Prop := a = e
def single (_ : Unit) (e : Bool) : Prop := e = true

theorem one_step :
    once single ∧ ordinary single () ∧ ¬ independent single () := by
  have unit : once single := fun _ _ _ h k => h.trans k.symm
  exact ⟨unit, reuse.mpr ⟨true, rfl⟩, (exact_obstruction _).mpr unit ()⟩

theorem double_without_two :
    attended path oneWalker ∧ independent path () ∧
    independent oneWalker () ∧ ¬ pairOn path oneWalker () := by
  have doubled : independent path () :=
    doubling.mpr ⟨true, false, trivial, trivial, by decide⟩
  refine ⟨fun _ _ _ => ⟨(), trivial⟩, doubled, doubled, ?_⟩
  rintro ⟨_, _, a, b, _, _, _, _, _, ne⟩
  exact ne (Subsingleton.elim a b)

theorem two_crossings :
    attended path separateWalkers ∧ once separateWalkers ∧
    pairOn path separateWalkers () ∧ (∀ a, ¬ independent separateWalkers a) := by
  have unit : once separateWalkers := fun _ _ _ h k => h.symm.trans k
  have cover : attended path separateWalkers := fun _ e _ => ⟨e, rfl⟩
  exact ⟨cover, unit, (two_agents cover unit ()).mp double_without_two.2.1,
    (exact_obstruction _).mpr unit⟩

theorem cycle_and_order :
    (∀ e, prior oneWalker (fun f e => f ≠ e) () e) ∧
    prior oneWalker (fun f e => f = false ∧ e = true) () true ∧
    ¬ prior oneWalker (fun f e => f = false ∧ e = true) () false := by
  refine ⟨?_, ⟨trivial, false, trivial, rfl, rfl⟩, ?_⟩
  · intro e
    exact ⟨trivial, !e, trivial, by cases e <;> decide⟩
  · rintro ⟨_, _, _, _, impossible⟩
    cases impossible

end Reconstruction

end Philosophy.Arguments.Mover
end
