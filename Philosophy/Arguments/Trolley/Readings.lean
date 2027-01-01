module

public import Philosophy.Arguments.Trolley.Reconstruction

/-!
# Foot and Thomson — The trolley problem

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Trolley

/-!
## Alternative premises

Can the trolley plan and permission from the exposed worker settle whether the means respect
rights?
-/

namespace Alternatives
open Reconstruction
structure Route where
  plan : Plan
  movedConsent : Bool
  accessAssault : Bool
  accessConsent : Bool

def clear (r : Route) := r.accessAssault = false ∨ r.accessConsent = true
def admissible (n : Nat) (r : Route) :=
  rightsTest n r.movedConsent r.plan ∧ clear r

theorem clean_route (n : Nat) (r : Route) (free : clear r) :
    admissible n r ↔ rightsTest n r.movedConsent r.plan :=
  ⟨And.left, fun h => ⟨h,free⟩⟩

theorem switch_control (n : Nat) (h : 1 < n) :
    admissible n ⟨loop,false,false,false⟩ ∧
    ¬ admissible n ⟨loop,false,true,false⟩ ∧
    ¬ admissible n ⟨loop,true,true,false⟩ := by
  have yes := (endpoint_limit n h).2.1
  exact ⟨⟨yes,Or.inl rfl⟩,fun e => by cases e.2 <;> contradiction,
    fun e => by cases e.2 <;> contradiction⟩

theorem no_old_classifier (n : Nat) (h : 1 < n) :
    ¬ ∃ f : Plan → Bool → Prop, ∀ r : Route, f r.plan r.movedConsent ↔ admissible n r := by
  rintro ⟨f,s⟩
  have test := switch_control n h
  exact test.2.1 ((s ⟨loop,false,true,false⟩).mp ((s ⟨loop,false,false,false⟩).mpr test.1))

theorem conflict (n : Nat) (r : Route) (driver : Bool) :
    (admissible n r ∧ ¬ priority n driver r.plan) ↔
      Advantage n r.plan ∧ (r.plan.turn = true ∨ r.movedConsent = true) ∧
      clear r ∧ driver = false := by
  rw [priority_iff]
  unfold admissible rightsTest
  cases driver <;> simp <;> grind

theorem consent_change :
    ¬ admissible 5 ⟨bridge,false,false,false⟩ ∧
    admissible 5 ⟨bridge,true,false,false⟩ ∧ ¬ priority 5 false bridge := by
  refine ⟨fun h => ?_, ⟨changes.1,Or.inl rfl⟩,roles.2.2.2⟩
  cases h.1.2 <;> contradiction
end Alternatives

/-!
## Boundary case

Does the Mayor’s promise bind only the Mayor, and must the diner have relied on it?
-/

namespace Boundary
open Reconstruction
inductive Actor where | mayor | employee | visitor
  deriving DecidableEq
inductive Scope where | personal | municipal | general
  deriving DecidableEq
open Actor Scope
structure Reading where
  scope : Scope
  requiresReliance : Bool
  deriving DecidableEq
structure Case where
  actor : Actor
  guaranteed : Bool
  relied : Bool
  riskAccepted : Bool
  released : Bool

def binds (s : Scope) (a : Actor) : Bool :=
  match a with
  | mayor => true
  | employee => s != personal
  | visitor => s == general

def protectedBy (r : Reading) (c : Case) :=
  c.guaranteed && binds r.scope c.actor && (!r.requiresReliance || c.relied) && !c.released

def permitted (r : Reading) (strong : Bool) (c : Case) (p : Plan) :=
  rightsTest 5 false p ∧ (p.turn = true → protectedBy r c = true → strong = false)

def lunch (a : Actor) (relied := true) : Case := ⟨a,true,relied,false,false⟩
def ordinaryCase : Case := ⟨visitor,false,false,false,false⟩

theorem test (r : Reading) (c : Case) :
    permitted r true c siding ↔ protectedBy r c = false := by
  simp [permitted, siding] <;> simp [rightsTest,advantage_iff,Effective,ordinary,run]

theorem examples (r : Reading) :
    permitted r true ordinaryCase siding ∧
    ¬ permitted r true (lunch mayor) siding ∧
    protectedBy r (lunch mayor) = true ∧ permitted r false (lunch mayor) siding ∧
    ¬ priority 5 false siding := by
  refine ⟨(test _ _).mpr rfl,?_,?_,⟨roles.2.2.1,fun _ _ => rfl⟩,roles.2.1⟩
  · rw [test]
    simp [protectedBy,lunch,binds]
  · simp [protectedBy,lunch,binds]

def sameOn (r s : Reading) (c : Case) :=
  permitted r true c siding ↔ permitted s true c siding

theorem identify (r s : Reading) :
    sameOn r s (lunch employee) ∧ sameOn r s (lunch visitor) ∧
    sameOn r s (lunch mayor false) ↔ r = s := by
  rcases r with ⟨(_|_|_),(_|_)⟩ <;> rcases s with ⟨(_|_|_),(_|_)⟩ <;>
    simp [sameOn,test,protectedBy,lunch,binds]

def separates (cases : Case → Prop) :=
  ∀ r s, (∀ c, cases c → sameOn r s c) → r = s
def probe (cases : Case → Prop) (a : Actor) (b : Bool) :=
  ∃ c, cases c ∧ c.actor = a ∧ c.guaranteed = true ∧ c.relied = b ∧ c.released = false

theorem need (cases : Case → Prop) (all : separates cases) :
    probe cases employee true ∧ probe cases visitor true ∧ probe cases mayor false := by
  have find (r s : Reading) (d : r ≠ s) :
      ∃ c, cases c ∧ ¬ sameOn r s c := by
    apply Classical.byContradiction
    intro missing
    exact d (all r s (fun c h => Classical.byContradiction
      (fun bad => missing ⟨c,h,bad⟩)))
  obtain ⟨c,hc,ec⟩ := find ⟨personal,true⟩ ⟨municipal,true⟩ (by decide)
  obtain ⟨v,hv,ev⟩ := find ⟨municipal,true⟩ ⟨general,true⟩ (by decide)
  obtain ⟨m,hm,em⟩ := find ⟨personal,true⟩ ⟨personal,false⟩ (by decide)
  refine ⟨⟨c,hc,?_⟩,⟨v,hv,?_⟩,⟨m,hm,?_⟩⟩
  · cases h : c.actor <;> simp [sameOn,test,protectedBy,h,binds] at ec ⊢ <;> grind
  · cases h : v.actor <;> simp [sameOn,test,protectedBy,h,binds] at ev ⊢ <;> grind
  · cases h : m.actor <;> simp [sameOn,test,protectedBy,h,binds] at em ⊢ <;> grind

theorem risk (r : Reading) :
    ¬ permitted r true {lunch mayor with riskAccepted := true} siding ∧
    permitted r true {lunch mayor with released := true} siding ∧
    ¬ permitted r true {lunch mayor with released := true} bridge := by
  refine ⟨?_,?_,fun h => (endpoint_limit 5 (by decide)).2.2 h.1⟩
  all_goals simp [test,protectedBy,lunch,binds]
def construedRelease (c : Case) := { c with released := c.released || c.riskAccepted }

theorem waiver_reading (r : Reading) :
    (∀ c, c.riskAccepted = false →
      (permitted r true (construedRelease c) siding ↔ permitted r true c siding)) ∧
    permitted r true (construedRelease {lunch mayor with riskAccepted := true}) siding ∧
    ¬ permitted r true {lunch mayor with riskAccepted := true} siding := by
  refine ⟨?_,?_,(risk r).1⟩
  · intro c h
    simp [test,protectedBy,construedRelease,h]
  · simp [test,protectedBy,construedRelease]

theorem priority_mask (r s : Reading) (c : Case) :
    (permitted r true c siding ∧ priority 5 false siding) ↔
    (permitted s true c siding ∧ priority 5 false siding) := by
  simp [roles.2.1]

/-- Hold the five alike and ask whether each has the same special
protection. No summation of rights or mixed cases is assumed. -/
def comparable (r : Reading) (c : Case) (each : Bool) (p : Plan) :=
  rightsTest 5 false p ∧ (p.turn = true → protectedBy r c = true → each = true)

theorem comparative (r : Reading) :
    (∀ c p, comparable r c false p ↔ permitted r true c p) ∧
    comparable r (lunch mayor) true siding ∧
    ¬ permitted r true (lunch mayor) siding ∧
    ¬ comparable r (lunch mayor) true bridge := by
  refine ⟨?_,⟨roles.2.2.1,fun _ _ => rfl⟩,(examples r).2.1,
    fun h => (endpoint_limit 5 (by decide)).2.2 h.1⟩
  intro c p
  simp [comparable,permitted]

end Boundary

/-!
## Related arguments

Does a rescue that could succeed without death necessarily avoid using death as a means?
-/

namespace Exchange
open Reconstruction

inductive Basis where | diversion | collision | death deriving DecidableEq
open Basis
def works (p : Plan) : Basis → Prop
  | diversion => p.turn = true ∧ p.rejoin = false
  | collision => p.impactStops = true
  | death => p.fatalityStops = true

def relies (p : Plan) (feature : Basis → Prop) :=
  (∃ b, works p b) ∧ ∀ b, works p b → feature b

theorem mechanism (p : Plan) : Effective p ↔ ∃ b, works p b := by
  constructor
  · simp [Effective,ordinary,run]
    rintro ((h|h)|h)
    · exact ⟨diversion,h⟩
    · exact ⟨collision,h⟩
    · exact ⟨death,h⟩
  · rintro ⟨b,h⟩
    cases b <;> simp_all [Effective,ordinary,run,works]

theorem projection (p : Plan) :
    (NeedsPerson p ↔ relies p (· ≠ diversion)) ∧
    (NeedsDeath p ↔ relies p (· = death)) := by
  have w : ∀ f : Basis → Prop, (∀ b, works p b → f b) ↔
      (works p diversion → f diversion) ∧ (works p collision → f collision) ∧
      (works p death → f death) := by
    intro f
    exact ⟨fun h => ⟨h _, h _,h _⟩,fun h b => by cases b; exact h.1; exact h.2.1; exact h.2.2⟩
  simp only [relies,← mechanism,w,NeedsPerson,NeedsDeath]
  simp [Effective,works,ordinary,run]

-- Selected causal route, held distinct from all the ways a rescue could work.
def accepts (b : Basis) (impactCounts : Bool) (consent : Bool) :=
  consent = true ∨ (b ≠ death ∧ (impactCounts = true → b ≠ collision))

theorem familiar (b : Basis) :
    (works siding b ↔ b = diversion) ∧ (works loop b ↔ b = collision) ∧
    (works bridge b ↔ b = collision) ∧
    (works sensor b ↔ b = death) := by
  cases b <;> simp [works,siding,loop,bridge,sensor]

theorem disagreement (count : Bool) :
    accepts diversion count false ∧ ¬ accepts death count false ∧
    ((accepts collision count false ↔ rightsTest 5 false loop) ↔ count = false) ∧
    ((accepts collision count false ↔ rightsTest 5 false bridge) ↔ count = true) := by
  cases count <;> simp [accepts,rightsTest,advantage_iff,Effective,ordinary,run,loop,bridge]

def dual : Plan := {loop with fatalityStops := true}

theorem redundant :
    works dual death ∧ works dual collision ∧ NeedsPerson dual ∧ ¬ NeedsDeath dual ∧
    accepts collision false false ∧ ¬ accepts death false false ∧
    (∀ a b c, run dual a b c = run loop a b c) := by
  simp [works,dual,loop,needs_person_iff,needs_death_iff,accepts,run]

def combined (n : Nat) (p : Plan) (b : Basis) (count move use : Bool) :=
  works p b ∧ rightsTest n move p ∧ accepts b count use

theorem permissions (count move use : Bool) :
    combined 5 siding diversion count move use ∧
    (combined 5 loop collision count move use ↔ count = false ∨ use = true) ∧
    (combined 5 bridge collision count move use ↔
      move = true ∧ (count = false ∨ use = true)) ∧
    (combined 5 sensor death count move use ↔ use = true) := by
  cases count <;> cases move <;> cases use <;>
    simp [combined,works,rightsTest,advantage_iff,Effective,ordinary,run,accepts,
      siding,bridge,loop,sensor]

def possible (n : Nat) (p : Plan) (count move use : Bool) :=
  ∃ b, combined n p b count move use

theorem choose_route (n : Nat) (p : Plan) (count move : Bool) :
    possible n p count move false ↔
      rightsTest n move p ∧ ¬ (if count then NeedsPerson p else NeedsDeath p) := by
  have h : rightsTest n move p → ∃ b, works p b :=
    fun ok => (mechanism p).mp ((advantage_iff _ _).mp ok.1).1
  cases count
  · rw [(projection p).2]
    simp [possible,combined,accepts,relies]
    grind
  · rw [(projection p).1]
    simp [possible,combined,accepts,relies]
    constructor
    · rintro ⟨b,w,r,g,t⟩
      exact ⟨r,fun _ => by cases b <;> simp_all⟩
    · rintro ⟨r,a⟩
      obtain ⟨b,w⟩ := h r
      exact ⟨diversion,a b w,r,by decide,by decide⟩

theorem informed (n : Nat) (p : Plan) (count move : Bool) :
    possible n p count move true ↔ rightsTest n move p := by
  constructor
  · rintro ⟨b,_,h,_⟩
    exact h
  · intro r
    obtain ⟨b,w⟩ := (mechanism p).mp ((advantage_iff _ _).mp r.1).1
    exact ⟨b,w,r,.inl rfl⟩

theorem overdetermination :
    possible 5 dual false false false ∧ ¬ combined 5 dual death false false false ∧
    ¬ possible 5 dual true false false := by
  simp [choose_route,combined,accepts,dual,loop,rightsTest,advantage_iff,Effective,
    ordinary,run,needs_person_iff,needs_death_iff]

-- A nonhuman object can cause impact but cannot trigger a death sensor.
def object (p : Plan) := (p.turn && !p.rejoin) || p.impactStops

theorem substitution (p : Plan) :
    (object p = (run p true true true).safe) ∧
    ((Effective p ∧ object p = false) ↔ NeedsDeath p) := by
  simp [object,run,NeedsDeath]

theorem substitute_cases :
    object loop = true ∧ object bridge = true ∧ object sensor = false ∧
    (run loop true false false).safe = false ∧
    (run loop true true true).hit = true ∧ (run loop true true true).dead = false ∧
    ¬ combined 5 loop collision true false false ∧
    combined 5 loop collision true false true ∧ ¬ combined 5 bridge collision true false true ∧
    combined 5 bridge collision true true true := by
  simp [object,run,loop,bridge,sensor,combined,rightsTest,advantage_iff,Effective,
    ordinary,works,accepts]
end Exchange

end Philosophy.Arguments.Trolley
end
