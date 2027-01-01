module

public import Std

/-!
# Foot and Thomson — The trolley problem

May a bystander turn a trolley toward one person to save five if the rescue depends on that
person stopping it?
-/

@[expose] public section
namespace Philosophy.Arguments.Trolley

/-! Compare an outcome test, two counterfactual probes, a constraint on
    means, and a priority rule for negative duties. -/
namespace Reconstruction

structure Plan where
  turn : Bool       -- move the trolley to a siding rather than move the person
  rejoin : Bool     -- siding rejoins the main line before the group
  impactStops : Bool
  fatalityStops : Bool  -- alternative mechanism activated only by death

structure Outcome where
  hit : Bool
  dead : Bool
  safe : Bool   -- everyone in the group survives

/-- The group stops the trolley on the unaltered route. On intervention
    the exposed individual is hit when present. Survival can be imposed
    without altering the impact. -/
def run (p : Plan) (act present protect : Bool) : Outcome :=
  let hit := act && present
  let dead := hit && !protect
  let diverted := act && p.turn && !p.rejoin
  let safe := diverted || (hit && p.impactStops) || (dead && p.fatalityStops)
  ⟨hit, dead, safe⟩

def ordinary (p : Plan) (act : Bool) := run p act true false
def toll (n : Nat) (o : Outcome) := (if o.safe then 0 else n) + (if o.dead then 1 else 0)
def Effective (p : Plan) := (ordinary p true).safe = true
def Advantage (n : Nat) (p : Plan) :=
  toll n (ordinary p true) < toll n (ordinary p false)

theorem baseline (n : Nat) (p : Plan) : toll n (ordinary p false) = n := by
  simp [toll, ordinary, run]

theorem advantage_iff (n : Nat) (p : Plan) :
    Advantage n p ↔ Effective p ∧ 1 < n := by
  unfold Advantage Effective
  rw [baseline]
  have fatal : (ordinary p true).dead = true := rfl
  cases h : (ordinary p true).safe <;> simp [toll,h,fatal]

/-- A means test can focus on dependence on the death or on the
    presence of the individual. The interventions differ. -/
def NeedsDeath (p : Plan) := Effective p ∧ (run p true true true).safe = false
def NeedsPerson (p : Plan) := Effective p ∧ (run p true false false).safe = false

theorem needs_person_iff (p : Plan) :
    NeedsPerson p ↔ (p.turn = false ∨ p.rejoin = true) ∧
      (p.impactStops = true ∨ p.fatalityStops = true) := by
  simp [NeedsPerson, Effective, ordinary, run]
  grind

theorem needs_death_iff (p : Plan) :
    NeedsDeath p ↔ (p.turn = false ∨ p.rejoin = true) ∧
      p.impactStops = false ∧ p.fatalityStops = true := by
  simp [NeedsDeath, Effective, ordinary, run]
  grind

theorem stricter (p : Plan) (h : NeedsDeath p) : NeedsPerson p := by
  obtain ⟨a,_,b⟩ := (needs_death_iff p).mp h
  exact (needs_person_iff p).mpr ⟨a,.inr b⟩

/-- These complete outcome tables are determined by three measurements. -/
def signatureOf (p : Plan) : Bool × Bool × Bool :=
  ((run p true false false).safe, (run p true true true).safe, (ordinary p true).safe)

theorem recover (p : Plan) (a b c : Bool) :
    run p a b c =
      ⟨a && b, a && b && !c,
       if !a then false else if !b then (signatureOf p).1
       else if c then (signatureOf p).2.1 else (signatureOf p).2.2⟩ := by
  cases a <;> cases b <;> cases c <;> simp [ordinary,run,signatureOf]

theorem identifiable (p q : Plan) :
    (∀ a b c, run p a b c = run q a b c) ↔ signatureOf p = signatureOf q := by
  constructor
  · intro h
    simp only [signatureOf, ordinary, h]
  · intro h a b c
    rw [recover p, recover q, h]

/-! A single pre-existing threat and one available intervention. -/

def deathTest (n : Nat) (p : Plan) := Advantage n p ∧ ¬NeedsDeath p
def personTest (n : Nat) (p : Plan) := Advantage n p ∧ ¬NeedsPerson p

/-- The independent rights assumption. There is no prior violation by
    moving the trolley. Forcibly moving a person requires authorization.
    The eventual death is a separate matter. -/
def rightsTest (n : Nat) (consent : Bool) (p : Plan) :=
  Advantage n p ∧ (p.turn = true ∨ consent = true)

theorem rights_difference (n : Nat) (p q : Plan) (same : signatureOf p = signatureOf q)
    (gain : Advantage n p) :
    (rightsTest n false p ∧ ¬rightsTest n false q) ↔ p.turn = true ∧ q.turn = false := by
  have gainQ : Advantage n q := by
    unfold Advantage ordinary at gain ⊢
    simp only [(identifiable p q).mpr same] at gain
    exact gain
  simp [rightsTest,gain,gainQ]

/-- The driver, unlike the bystander, is already driving into the group
    on doing nothing. This classification is contested. -/
def killed (n : Nat) (driving : Bool) (p : Plan) (act : Bool) :=
  if act || driving then toll n (ordinary p act) else 0

def priority (n : Nat) (driving : Bool) (p : Plan) :=
  killed n driving p true < killed n driving p false ∨
  (killed n driving p true = killed n driving p false ∧ Advantage n p)

theorem priority_iff (n : Nat) (d : Bool) (p : Plan) :
    priority n d p ↔ d = true ∧ Advantage n p := by
  cases d
  · have h : toll n (ordinary p true) ≠ 0 := by
      simp [toll,ordinary,run]
    simp [priority,killed,h]
  · simp [priority,killed,Advantage]

def siding : Plan := ⟨true,false,false,false⟩
def loop : Plan := ⟨true,true,true,false⟩
def bridge : Plan := ⟨false,false,true,false⟩
def sensor : Plan := ⟨true,true,false,true⟩

theorem five :
    (∀ p, p = siding ∨ p = loop ∨ p = bridge →
      toll 5 (ordinary p false) = 5 ∧ toll 5 (ordinary p true) = 1) ∧
    deathTest 5 siding ∧ deathTest 5 loop ∧ deathTest 5 bridge ∧
    personTest 5 siding ∧ ¬personTest 5 loop ∧ ¬personTest 5 bridge ∧
    rightsTest 5 false siding ∧ rightsTest 5 false loop ∧
    ¬rightsTest 5 false bridge := by
  constructor
  · rintro _ (rfl|rfl|rfl) <;> simp [toll,ordinary,run,siding,loop,bridge]
  · simp [deathTest,personTest,rightsTest,advantage_iff,needs_death_iff,needs_person_iff,
      Effective,ordinary,run,siding,loop,bridge]

theorem endpoint_limit (n : Nat) (enough : 1 < n) :
    (∀ a b c, run loop a b c = run bridge a b c) ∧
    rightsTest n false loop ∧ ¬rightsTest n false bridge := by
  have eq : signatureOf loop = signatureOf bridge := rfl
  exact ⟨(identifiable ..).mpr eq,
    (rights_difference n _ _ eq ((advantage_iff ..).mpr ⟨rfl,enough⟩)).mpr ⟨rfl,rfl⟩⟩

/-- A rule permitted to inspect the full intervention response and the
    group size still cannot recover the proposed distinction. -/
theorem no_outcome_rule {n : Nat} (enough : 1 < n) :
    ¬∃ rule : Nat → (Bool → Bool → Bool → Outcome) → Prop,
      ∀ p, rule n (run p) ↔ rightsTest n false p := by
  rintro ⟨rule,h⟩
  obtain ⟨same,allowed,denied⟩ := endpoint_limit n enough
  have eq : run loop = run bridge := funext fun a => funext fun b => funext (same a b)
  have yes := (h loop).mpr allowed
  rw [eq] at yes
  exact denied ((h bridge).mp yes)

theorem roles :
    priority 5 true siding ∧ ¬priority 5 false siding ∧
    rightsTest 5 false siding ∧ ¬priority 5 false bridge := by
  simp [priority_iff, rightsTest, advantage_iff, Effective, ordinary, run, siding]

theorem changes :
    rightsTest 5 true bridge ∧ ¬personTest 5 bridge ∧
    Advantage 5 sensor ∧ NeedsDeath sensor ∧ ¬deathTest 5 sensor := by
  simp [rightsTest,personTest,deathTest,advantage_iff,needs_person_iff,needs_death_iff,
    Effective,ordinary,run,bridge,sensor]

/- A distinct question raised by Thomson's later three-option case.
   Can adding a voluntary way to bear the cost change the permission
   to impose it on the worker? Test a fixed relation of strict defeat.
   This is a reconstruction of menu dependence, not her consent argument. -/
namespace Bystander

inductive Move where
  | abstain
  | turn
  | volunteer
open Move
abbrev Defeat := Move → Move → Prop

def available (third : Bool) (x : Move) := x ≠ volunteer ∨ third = true

def permits (r : Defeat) (third : Bool) (x : Move) :=
  available third x ∧ ∀ y, available third y → ¬ r y x

def Three (r : Defeat) :=
  permits r true abstain ∧ permits r true volunteer ∧ ¬ permits r true turn

def Strict (r : Defeat) :=
  (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z)

def NegativeTransitive (r : Defeat) :=
  ∀ x y z, ¬ r x y → ¬ r y z → ¬ r x z

theorem missing_defeater {r : Defeat} (h : Three r) :
    permits r false turn ↔ r volunteer turn ∧ ¬ r abstain turn ∧ ¬ r turn turn := by
  constructor
  · intro p
    refine ⟨?_,p.2 _ (.inl (by intro eq; cases eq)),p.2 _ (.inl (by intro eq; cases eq))⟩
    apply Classical.byContradiction
    intro no
    apply h.2.2
    refine ⟨.inr rfl,?_⟩
    intro x _
    cases x with
    | abstain => exact p.2 _ (.inl (by intro eq; cases eq))
    | turn => exact p.2 _ (.inl (by intro eq; cases eq))
    | volunteer => exact no
  rintro ⟨_,a,b⟩
  refine ⟨.inl (by intro eq; cases eq),?_⟩
  intro x hx
  cases x with
  | abstain => exact a
  | turn => exact b
  | volunteer => simp [available] at hx

-- Only one instance of negative transitivity is at issue.
theorem transfer_iff {r : Defeat} (ir : ∀ x, ¬ r x x) (h : Three r) :
    (¬ permits r false turn) ↔
      (¬ r volunteer abstain → ¬ r abstain turn → ¬ r volunteer turn) := by
  rw [missing_defeater h]
  constructor
  · exact fun no _ b a => no ⟨a,b,ir _⟩
  · exact fun rule p => rule (h.1.2 _ (.inr rfl)) p.2.1 p.1

theorem weak_order_transfer {r : Defeat} (s : Strict r) (n : NegativeTransitive r)
    (h : Three r) : ¬ permits r false turn :=
  (transfer_iff s.1 h).mpr (n _ _ _)

-- Both omission and volunteering are permitted on the larger menu.
-- Compare blocking a switch only by a voluntary alternative with
-- blocking it also by the still available option of doing nothing.
def costly (x y : Move) := x = volunteer ∧ y = turn
def categorical (x y : Move) := x ≠ turn ∧ y = turn

theorem three_example {r : Defeat} (hold : ∀ x y, r x y → y = turn) (v : r volunteer turn) :
    Three r :=
  ⟨⟨.inr rfl,fun x _ h => Move.noConfusion (hold x _ h)⟩,
    ⟨.inr rfl,fun x _ h => Move.noConfusion (hold x _ h)⟩,
    fun h => h.2 _ (.inr rfl) v⟩

theorem two_verdicts :
    Strict costly ∧ Three costly ∧ permits costly false turn ∧ ¬ NegativeTransitive costly ∧
    Strict categorical ∧ Three categorical ∧ ¬ permits categorical false turn ∧
    NegativeTransitive categorical := by
  have c : Three costly := three_example (fun _ _ h => h.2) ⟨rfl,rfl⟩
  have s : Strict categorical :=
    ⟨fun _ h => h.1 h.2,fun _ _ _ h k => (k.1 h.2).elim⟩
  have t : Three categorical :=
    three_example (fun _ _ h => h.2) ⟨(by intro he; cases he),rfl⟩
  have n : NegativeTransitive categorical := by
    intro x y z xy yz h
    exact yz ⟨fun eq => xy ⟨h.1,eq⟩,h.2⟩
  refine ⟨⟨?_,?_⟩,c,(missing_defeater c).mpr ?_,?_,s,t,weak_order_transfer s n t,n⟩
  · exact fun _ h => Move.noConfusion (h.1.symm.trans h.2)
  · exact fun _ _ _ h k => Move.noConfusion (h.2.symm.trans k.1)
  · simp [costly]
  intro neg
  exact neg volunteer abstain turn (by simp [costly]) (by simp [costly]) ⟨rfl,rfl⟩

end Bystander
end Reconstruction

end Philosophy.Arguments.Trolley
end
