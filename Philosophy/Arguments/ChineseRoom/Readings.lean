module

public import Philosophy.Arguments.ChineseRoom.Reconstruction

/-!
# Searle — The Chinese Room

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ChineseRoom

/-!
## Alternative premises

Does a bare room count against a claim about a cognitively richer program?
-/

namespace Alternatives
open Reconstruction

def eligible (rich : Layout → Prop) (l : Layout) (x : Role) :=
  Whole l x ∨ (rich l ∧ x = .guest)

def denied (p : Bool) (scope rich : Layout → Prop) :=
  Refutes (License p true) .speaker (fun l => Runs l ∧ scope l) (eligible rich)

theorem scope_test (scope rich : Layout → Prop) :
    denied true scope rich ↔ ∃ l, scope l ∧ ¬ rich l := by
  unfold denied
  rw [transfer_iff]
  constructor
  · rintro ⟨l, ⟨_, hs⟩, force⟩
    refine ⟨l,hs,?_⟩
    intro hr
    have path := force .guest (.inr ⟨hr,rfl⟩)
    cases path with
    | via edge _ =>
      rcases edge with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> cases h
  · rintro ⟨l, hs, missing⟩
    refine ⟨l, ⟨both_run _,hs⟩,?_⟩
    rintro x (w | ⟨hr,_⟩)
    · have step : Path (License true true) .process .speaker :=
        .via (.inr ⟨rfl,rfl,rfl⟩) (.stay _)
      cases l with
      | ledger =>
        change x = .system at w
        subst x
        exact .via (.inl ⟨rfl,rfl,rfl⟩) step
      | memorized =>
        change x = .process at w
        subst x
        exact step
    · exact False.elim (missing hr)

def inner (l : Layout) := l = .memorized

theorem comparison :
    denied true (fun _ => True) inner ∧
    ¬ denied true inner inner ∧ Runs .memorized ∧ inner .memorized := by
  exact ⟨(scope_test _ _).mpr ⟨.ledger,trivial,by intro h; cases h⟩,
    fun h => by obtain ⟨_,yes,no⟩ := (scope_test _ _).mp h; exact no yes,
    both_run _,rfl⟩

theorem transfer_matters : ¬ denied false (fun _ => True) inner := by
  intro blocked
  let u := fun x : Role => x = .system ∨ x = .guest
  have law : Respects (License false true) u := by
    rintro _ _ (⟨h,_,_⟩ | ⟨_,rfl,rfl⟩) hu
    · cases h
    · rcases hu with h | h <;> cases h
  apply blocked u law (by rintro (h|h) <;> cases h)
  intro l _
  cases l with
  | ledger => exact ⟨.system,.inl rfl,.inl rfl⟩
  | memorized => exact ⟨.guest,.inr ⟨rfl,rfl⟩,.inr rfl⟩
end Alternatives

/-!
## Boundary case

Can the same Chinese dialogue conceal loss of an instruction that guided another action before
memorization?
-/

namespace Boundary
open Reconstruction
open Layout Role

abbrev Carrier (l : Layout) := Storage l × Bool

def extended (l : Layout) : Machine (Carrier l) where
  start := ((room l).start,false)
  step s c := ((room l).step s.1 c,s.2)
  reply s c := (room l).reply s.1 c

def learn (cue : Bool) : Carrier .ledger :=
  ((room .ledger).step (room .ledger).start (if cue then .shapeB else .shapeA),cue)

def migrate (f : Bool → Bool) (s : Carrier .ledger) : Carrier .memorized :=
  ((s.1.2,s.1.1),f s.2)

def interrupt (l : Layout) (s : Carrier l) :=
  (extended l).step ((extended l).step s .shapeA) .clear

def act (f readout : Bool → Bool) (cue : Bool) :=
  readout (interrupt .memorized (migrate f (learn cue))).2

theorem implements_room (l : Layout) : Implements (extended l) (room l) Prod.fst :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem same_dialogue {J : Type} (f : Bool → Bool) (s : Carrier .ledger) (t : Test J) :
    conduct (extended .ledger) s t =
      conduct (extended .memorized) (migrate f s) t := by
  rw [all_exchanges (implements_room .ledger),all_exchanges (implements_room .memorized),
    all_exchanges (both_run .ledger), all_exchanges (both_run .memorized)]
  rfl

theorem misleading_success :
    act (fun _ => false) id false = false ∧
    act (fun _ => false) id true ≠ true ∧
    (∀ c, act id id c = c) := by
  exact ⟨rfl,by decide,fun _ => rfl⟩

def Retains (f readout : Bool → Bool) := ∀ cue, act f readout cue = cue
def CanRecover (f : Bool → Bool) := ∃ readout, Retains f readout

theorem criterion (f : Bool → Bool) : CanRecover f ↔ f false ≠ f true := by
  constructor
  · rintro ⟨readout,h⟩ eq
    have a : readout (f false) = false := h false
    have b : readout (f true) = true := h true
    rw [eq,b] at a
    contradiction
  intro ne
  refine ⟨fun x => if x = f false then false else true, ?_⟩
  intro cue
  change (if f cue = f false then false else true) = cue
  cases cue <;> simp [ne.symm]

def Eligible (guestReady : Prop) (l : Layout) (x : Role) :=
  Whole l x ∨ (x = .guest ∧ (l = .ledger ∨ guestReady))

def Defeat (ready : Prop) (inheritMind : Bool) :=
  Refutes (License true inheritMind) .speaker Runs (Eligible ready)

theorem guest_test (ready : Prop) (inheritMind : Bool) :
    Defeat ready inheritMind ↔ inheritMind = true ∧ ¬ ready := by
  constructor
  · intro block
    constructor
    · apply (universal_iff true inheritMind).mp
      intro u law no claim
      apply block u law no
      intro l run
      obtain ⟨x,e,h⟩ := claim l run
      exact ⟨x,Or.inl e,h⟩
    intro ok
    let u : Role → Prop := fun x => x = .guest
    have law : Respects (License true inheritMind) u := by
      rintro _ _ (⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) h <;> cases h
    exact block u law (by intro h; cases h)
      (fun _ _ => ⟨.guest, Or.inr ⟨rfl,Or.inr ok⟩,rfl⟩)
  rintro ⟨inh,no⟩ u law denial claim
  obtain ⟨x,h,yes⟩ := claim .memorized (both_run _)
  rcases h with e | ⟨_,eq|ok⟩
  · change x = .process at e
    exact denial (law x .speaker (Or.inr ⟨inh,e,rfl⟩) yes)
  · cases eq
  exact no ok

theorem encoding_probe :
    Defeat (Retains Bool.not id) true ∧
    ¬ Defeat (CanRecover Bool.not) true ∧
    Defeat (CanRecover (fun _ => false)) true ∧
    ¬ Defeat (CanRecover (fun _ => false)) false ∧
    ¬ Defeat (Retains id id) true := by
  rw [guest_test,guest_test,guest_test,guest_test,guest_test,criterion,criterion]
  have ne : (!false) ≠ (!true) := by decide
  exact ⟨⟨rfl,fun h => ne (by have k : (!false) = false := h false; exact k)⟩,
    fun h => h.2 ne, ⟨rfl,fun n => n rfl⟩,fun h => Bool.false_ne_true h.1,
    fun h => h.2 (fun _ => rfl)⟩

abbrev Controller := Bool → Bool → Bool → Bool

def plan (stored reminder authorized : Bool) := if authorized then reminder else stored
def replay : Controller := fun _ reminder _ => reminder
def rigid : Controller := fun stored _ _ => stored

def action (f : Bool → Bool) (c : Controller) (cue reminder auth : Bool) :=
  c (act f id cue) reminder auth

def Familiar (f : Bool → Bool) (c : Controller) :=
  ∀ cue, action f c cue cue false = cue

def Independent (f : Bool → Bool) (c : Controller) :=
  ∀ cue prompt, action f c cue prompt false = cue

def Revisable (f : Bool → Bool) (c : Controller) :=
  Independent f c ∧ ∀ cue prompt, action f c cue prompt true = prompt

theorem changed_cues :
    Familiar (fun _ => false) replay ∧ ¬ Independent (fun _ => false) replay ∧
    Independent id rigid ∧ ¬ Revisable id rigid ∧ Revisable id plan := by
  refine ⟨fun _ => rfl,?_,fun _ _ => rfl,?_,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩
  · intro h
    have e : false = true := h true false
    contradiction
  intro h
  have e : false = true := h.2 false true
  contradiction

theorem controller_iff (f : Bool → Bool) :
    (∃ c, Revisable f c) ↔ CanRecover f := by
  constructor
  · rintro ⟨c,ok,_⟩
    exact ⟨fun bit => c bit false false,fun cue => ok cue false⟩
  rintro ⟨readout,h⟩
  exact ⟨fun b => plan (readout b), fun cue _ => h cue,fun _ _ => rfl⟩

theorem return_to_room :
    ¬ Defeat (Familiar (fun _ => false) replay) true ∧
    Defeat (Revisable (fun _ => false) replay) true ∧
    Defeat (Revisable id rigid) true ∧
    ¬ Defeat (Revisable id plan) true ∧
    ¬ Defeat (Revisable id rigid) false := by
  have h := changed_cues
  rw [guest_test,guest_test,guest_test,guest_test,guest_test]
  exact ⟨fun x => x.2 h.1,⟨rfl,fun r => h.2.1 r.1⟩,⟨rfl,h.2.2.2.1⟩,
    fun x => x.2 h.2.2.2.2,fun x => Bool.false_ne_true x.1⟩
theorem after_distraction {J : Type} (f g : Bool → Bool) (a b : Bool) (t : Test J) :
    conduct (extended .memorized) (interrupt .memorized (migrate f (learn a))) t =
    conduct (extended .memorized) (interrupt .memorized (migrate g (learn b))) t := by
  rw [all_exchanges (implements_room .memorized), all_exchanges (implements_room .memorized)]
  cases a <;> cases b <;> rfl

def decode : Controller := fun bit => plan (!bit)

theorem actual_use :
    Revisable Bool.not decode ∧ ¬ Revisable Bool.not plan ∧
    Defeat (Revisable Bool.not plan) true ∧ ¬ Defeat (Revisable Bool.not decode) true := by
  have yes : Revisable Bool.not decode := by
    exact ⟨fun cue _ => by cases cue <;> rfl,fun _ _ => rfl⟩
  have no : ¬ Revisable Bool.not plan := by
    intro h
    have e : true = false := h.1 false false
    contradiction
  rw [guest_test,guest_test]
  exact ⟨yes,no,⟨rfl,no⟩,fun h => h.2 yes⟩

def RichRuns (ready : Prop) (l : Layout) := Runs l ∧ (l = .ledger ∨ ready)

theorem scope_return (ready : Prop) :
    RichRuns ready .ledger ∧
    ¬ Refutes (License true true) .speaker (RichRuns ready) (Eligible ready) ∧
    Respects (License true true) (fun _ => False) ∧
    ¬ Suffices (RichRuns ready) (Eligible ready) (fun _ => False) := by
  have run : RichRuns ready .ledger := ⟨both_run _,Or.inl rfl⟩
  refine ⟨run,?_,fun _ _ _ f => f,?_⟩
  · intro block
    let u : Role → Prop := fun x => x = .guest
    have law : Respects (License true true) u := by
      rintro _ _ (⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) h <;> cases h
    exact block u law (by intro h; cases h)
      (fun _ h => ⟨.guest, Or.inr ⟨rfl,h.2⟩,rfl⟩)
  intro h
  obtain ⟨_,_,bad⟩ := h _ run
  exact bad
def before (cue reminder auth : Bool) :=
  plan (interrupt .ledger (learn cue)).2 reminder auth

theorem reference_action :
    (∀ cue reminder, before cue reminder false = cue ∧ before cue reminder true = reminder) ∧
    (∀ cue reminder auth, before cue reminder auth = action Bool.not decode cue reminder auth) ∧
    before true false false ≠ action (fun _ => false) replay true false false := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩,?_,by decide⟩
  intro cue prompt auth
  cases cue <;> rfl
end Boundary

/-!
## Related arguments

Does a causal link to a camera change what the operator’s ignorance rules out?
-/

namespace Exchange
open Reconstruction

open Role Layout
abbrev Wire := Bool → Bool → Bool
def eye : Wire := fun event _ => event
def relay : Wire := fun _ report => report
def card (b : Bool) := if b then Card.shapeB else Card.shapeA
def answer (l : Layout) (f : Wire) (event report : Bool) :=
  conduct (room l) (room l).start (askAfter (card (f event report)))

theorem ordinary (event : Bool) :
    answer ledger eye event event = answer memorized relay event event := by
  exact internalization _

def Tracks (f : Wire) :=
  ∃ read : Bool → Bool, ∀ event report, read (f event report) = event

theorem distinction :
    (∀ x, eye x x = relay x x) ∧ Tracks eye ∧ ¬Tracks relay := by
  refine ⟨fun _ => rfl, ⟨id,fun _ _ => rfl⟩,?_⟩
  rintro ⟨d,h⟩
  have eq := (h false false).symm.trans (h true false)
  contradiction

theorem initial :
    Refutes (License true true) speaker Runs Whole ∧
    ¬Refutes (License true false) speaker Runs Whole ∧
    (Respects (License true false) understandsSystems ∧
     ¬understandsSystems speaker ∧ Suffices Runs Whole understandsSystems) :=
  ⟨(universal_iff _ _).mpr rfl,fun h => Bool.false_ne_true ((universal_iff _ _).mp h),
    systems_reply _⟩

def gate (P : Prop) (u : Role → Prop) := ∀ x, understandsSystems x → u x → P
def objection (i : Bool) (P : Prop) :=
  ∀ u, Respects (License true i) u → gate P u → ¬u speaker → ¬Suffices Runs Whole u

theorem condition (i : Bool) (P : Prop) :
    objection i P ↔ i = true ∨ ¬P := by
  constructor
  · intro h
    cases i
    · right
      intro p
      obtain ⟨law,no,s⟩ := systems_reply true
      exact h _ law (fun _ _ _ => p) no s
    · exact Or.inl rfl
  rintro (hi|no) u law g denial s
  · exact (universal_iff true i).mpr hi u law denial s
  obtain ⟨x,hx,hu⟩ := s memorized (both_run _)
  exact no (g x (Or.inr hx) hu)

theorem routes :
    objection false (Tracks relay) ∧ ¬objection false (Tracks eye) ∧
    objection true (Tracks eye) ∧ objection true (Tracks relay) := by
  simp [condition,distinction.2.1,distinction.2.2]

-- Forced overwrite after the interface is distinct from a contrary assertion.
def invert (w : Wire) : Wire := fun x a => !(w x a)
def receive (w : Wire) (readout : Bool → Bool) (cut : Option Bool)
    (x a : Bool) := readout (cut.getD (w x a))

def Robust (w : Wire) (readout : Bool → Bool) :=
  ∀ x a, receive w readout none x a = x

theorem clamp :
    (∀ c x, receive (invert eye) (!·) c x x = receive (invert relay) (!·) c x x) ∧
    (∀ b x a, receive (invert eye) (!·) (some b) x a =
        receive (invert relay) (!·) (some b) x a) ∧
    (∀ b x a, receive (invert eye) (!·) (some b) x a = !b) := by
  exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem assertion :
    Robust (invert eye) (!·) ∧ ¬Robust (invert relay) (!·) ∧
    ¬Robust (invert eye) id ∧ Tracks (invert eye) := by
  refine ⟨?_,?_,?_,⟨(!·),?_⟩⟩
  · intro x a; cases x <;> rfl
  · intro h; have h₀ := h true false; contradiction
  · intro h; have h₀ := h true false; contradiction
  · intro x a; cases x <;> rfl

theorem installation :
    ¬objection false (Tracks (invert eye)) ∧
    objection false (Robust (invert eye) id) ∧
    ¬objection false (Robust (invert eye) (!·)) ∧
    objection false (Robust (invert relay) (!·)) ∧
    objection true (Robust (invert eye) (!·)) := by
  obtain ⟨ok,no,err,t⟩ := assertion
  simp [condition,ok,no,err,t]

-- A general role attribution can depend on its world connection.
inductive Route where | camera | blind | testimony
open Route
def wire : Route → Wire
  | camera | blind => invert eye
  | testimony => invert relay
def passes (r : Route) := Robust (wire r) (!·)
abbrev Account := Route → Role → Prop
def permitted (i : Bool) (u : Account) :=
  ∀ r, Respects (License true i) (u r) ∧ ¬u r speaker ∧ gate (passes r) (u r)
def Thesis (scope : Route → Prop) (eligible : Layout → Role → Prop) (u : Account) :=
  ∀ r, scope r → Suffices Runs eligible (u r)

theorem bare (i : Bool) (u : Account) (h : permitted i u) :
    ¬Thesis (fun _ => True) Whole u := by
  intro s
  obtain ⟨law,no,g⟩ := h testimony
  exact (condition i (passes testimony)).mpr (Or.inr assertion.2.1)
    _ law g no (s testimony trivial)

def selective : Account := fun r x => passes r ∧ understandsSystems x
theorem restricted :
    permitted false selective ∧ Thesis passes Whole selective ∧
    passes camera ∧ ¬passes testimony ∧
    permitted false (fun _ _ => False) ∧ ¬Thesis passes Whole (fun _ _ => False) := by
  obtain ⟨law,no,good⟩ := systems_reply true
  refine ⟨fun _ => ⟨fun _ _ e h => ⟨h.1, law _ _ e h.2⟩, fun h => no h.2,
    fun _ _ h => h.1⟩,?_,assertion.1,assertion.2.1,?_,?_⟩
  · intro r hr l run
    obtain ⟨x,h,v⟩ := good l run
    exact ⟨x,h,hr,v⟩
  · intro r; exact ⟨fun _ _ _ p => p,id,fun _ _ p => p.elim⟩
  · intro h; obtain ⟨_,_,p⟩ := h camera assertion.1 ledger (both_run _); exact p

theorem inherit_again (u : Account) (h : permitted true u) :
    ¬Thesis passes Whole u := by
  intro s
  exact initial.1 _ (h camera).1 (h camera).2.1 (s camera assertion.1)

theorem guest :
    let u : Account := fun r x => passes r ∧ x = Role.guest
    permitted true u ∧ Thesis passes Created u ∧ ¬Thesis passes Whole u := by
  intro u
  have h : permitted true u := by
    intro r
    constructor
    · rintro x y (⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) ⟨_,e⟩ <;> cases e
    exact ⟨(fun p => by cases p.2), fun _ _ p => p.1⟩
  exact ⟨h,fun _ p _ _ => ⟨.guest, Or.inr rfl,p,rfl⟩,inherit_again u h⟩

-- Only the blind recoder occupies the role at issue in Searle's substitution.
def hasOperator : Route → Bool
  | blind => true
  | _ => false
def localLaw (u : Account) :=
  ∀ r, Respects (License true (hasOperator r)) (u r) ∧ ¬u r speaker ∧ gate (passes r) (u r)
def automatic (r : Route) := passes r ∧ hasOperator r = false

theorem blind_case :
    (∀ c x a, receive (wire camera) (!·) c x a = receive (wire blind) (!·) c x a) ∧
    passes blind ∧ ¬automatic blind ∧ automatic camera :=
  ⟨fun _ _ _ => rfl,assertion.1, fun p => Bool.false_ne_true p.2.symm,assertion.1,rfl⟩

theorem range (scope : Route → Prop) (hin : ∀ r, scope r → passes r) :
    (∀ u, localLaw u → ¬Thesis scope Whole u) ↔ scope blind := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    let u : Account := fun r x => scope r ∧ understandsSystems x
    apply h u
    · intro r
      obtain ⟨law,den,_⟩ := systems_reply true
      refine ⟨?_, fun p => den p.2, fun _ _ p => hin r p.1⟩
      intro x y e p
      have hh : hasOperator r = false := by
        cases r
        · rfl
        · exact (no p.1).elim
        · rfl
      rw [hh] at e
      exact ⟨p.1,law x y e p.2⟩
    · intro r hr l run
      obtain ⟨x,hx,yes⟩ := (systems_reply true).2.2 l run
      exact ⟨x,hx,hr,yes⟩
  intro hb u h s
  exact initial.1 _ (h blind).1 (h blind).2.1 (s blind hb)

theorem substitution :
    (∀ u, localLaw u → ¬Thesis passes Whole u) ∧
    ¬(∀ u, localLaw u → ¬Thesis automatic Whole u) ∧
    localLaw (fun _ _ => False) ∧ ¬Thesis automatic Whole (fun _ _ => False) := by
  refine ⟨(range passes (fun _ p => p)).mpr blind_case.2.1,
    fun h => blind_case.2.2.1 ((range automatic (fun _ p => p.1)).mp h),
    fun _ => ⟨fun _ _ _ p => p,id,fun _ _ p => p.elim⟩,?_⟩
  intro h
  obtain ⟨_,_,p⟩ := h camera blind_case.2.2.2 ledger (both_run _)
  exact p

end Exchange

end Philosophy.Arguments.ChineseRoom
end
