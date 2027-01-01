module

public import Init

/-!
# Accepting arguments under attack

The attack relation is an input. Phan Minh Dung (1995), §§2.1–2.2, defines
defense and the preferred, stable and grounded semantics on such a relation.
For skeptical acceptance of a conclusion, Strasser and Antonelli, SEP
*Non-monotonic Logic* §3.3, distinguish finding a reason in each preferred
extension from finding one reason common to all of them.

The lamp adapts the entry’s example of an undercutter. The road example
interprets its four-argument graph. The final countermodel tests stability.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Attack

abbrev Graph (A : Type) := A → A → Prop
abbrev Position (A : Type) := A → Prop

variable {A : Type} {r : Graph A} {s t : Position A}

def Includes (t s : Position A) := ∀ a, s a → t a

def Hits (r : Graph A) (s : Position A) (a : A) := ∃ b, s b ∧ r b a

def ConflictFree (r : Graph A) (s : Position A) := ∀ a, s a → ¬ Hits r s a

/-- Dung's characteristic function sends a position to all arguments it defends. -/
def Defended (r : Graph A) (s : Position A) (a : A) :=
  ∀ b, r b a → Hits r s b

def Admissible (r : Graph A) (s : Position A) :=
  ConflictFree r s ∧ Includes (Defended r s) s

/-- Maximal by inclusion. -/
def Preferred (r : Graph A) (s : Position A) :=
  Admissible r s ∧ ∀ t, Admissible r t → Includes t s → Includes s t

/-- Each argument is either accepted or attacked by the extension. -/
def Stable (r : Graph A) (s : Position A) :=
  ConflictFree r s ∧ ∀ a, s a ∨ Hits r s a

/-- Comparison with Dung's Definition 13. The reverse implication uses
classical case analysis on membership in an arbitrary position. -/
theorem stable_iff (r : Graph A) (s : Position A) :
    Stable r s ↔ ConflictFree r s ∧ ∀ a, ¬ s a → Hits r s a := by
  refine ⟨fun h => ⟨h.1, fun a outside => (h.2 a).resolve_left outside⟩, ?_⟩
  rintro ⟨free, hit⟩
  exact ⟨free, fun a => (Classical.em (s a)).imp_right (hit a)⟩

/-- Take the intersection of all positions closed under defense. -/
def Grounded (r : Graph A) (a : A) :=
  ∀ s, Includes s (Defended r s) → s a

theorem defense_mono (sub : Includes t s) : Includes (Defended r t) (Defended r s) := by
  intro a h b edge
  obtain ⟨c, hc, attack⟩ := h b edge
  exact ⟨c, sub c hc, attack⟩

theorem defense_free (free : ConflictFree r s) : ConflictFree r (Defended r s) := by
  rintro a ha ⟨b, hb, ba⟩
  obtain ⟨c, hc, cb⟩ := ha b ba
  exact free c hc (hb c cb)

theorem preferred_closed (h : Preferred r s) : Includes s (Defended r s) :=
  h.2 _ ⟨defense_free h.1.1, defense_mono h.1.2⟩ h.1.2

theorem stable_preferred (h : Stable r s) : Preferred r s := by
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · intro a ha b attack
    exact (h.2 b).resolve_left fun hb => h.1 a ha ⟨b, hb, attack⟩
  · intro t ht sub a ha
    rcases h.2 a with accepted | ⟨b, hb, attack⟩
    · exact accepted
    · exact (ht.1 a ha ⟨b, sub b hb, attack⟩).elim

/-- The intersection is a fixed point. Its definition gives leastness
among all fixed points, even when the graph is infinite. -/
theorem grounded_iff (r : Graph A) (a : A) :
    Grounded r a ↔ Defended r (Grounded r) a := by
  have closed : Includes (Grounded r) (Defended r (Grounded r)) :=
    fun x hx t ht => ht x (defense_mono (fun y hy => hy t ht) x hx)
  exact ⟨fun h => h _ (defense_mono closed), closed a⟩

theorem grounded_preferred (h : Preferred r s) : Includes s (Grounded r) :=
  fun _ ha => ha s (preferred_closed h)

/-- No grounded argument can attack a defended argument whose defenders
are themselves safe from grounded attack. This gives conflict freedom. -/
theorem grounded_admissible (r : Graph A) : Admissible r (Grounded r) := by
  let safe := fun x => ¬ Hits r (Grounded r) x
  have closed : Includes safe (Defended r safe) := by
    rintro a ha ⟨b, hb, ba⟩
    obtain ⟨c, hc, cb⟩ := ha b ba
    exact hc ((grounded_iff r b).mp hb c cb)
  exact ⟨fun _ ha => ha safe closed, fun a => (grounded_iff r a).mp⟩

def Credulous (r : Graph A) (a : A) := ∃ s, Preferred r s ∧ s a
def Skeptical (r : Graph A) (a : A) := ∀ s, Preferred r s → s a

/-- The predicate reason picks out arguments for the conclusion of interest. -/
def InEach (r : Graph A) (reason : Position A) :=
  ∀ s, Preferred r s → ∃ a, reason a ∧ s a

def CommonReason (r : Graph A) (reason : Position A) :=
  ∃ a, reason a ∧ Skeptical r a

theorem in_each_of_common {reason : Position A} (h : CommonReason r reason) :
    InEach r reason := by
  obtain ⟨a, ha, kept⟩ := h
  exact fun s hs => ⟨a, ha, kept s hs⟩

namespace Lamp

/- A sample looks red. A claim about tinted lighting challenges the inference
to red. A log showing the tint was disabled can undercut that challenge.
We vary only the last attack. The log is present in both graphs. -/
inductive Argument where
  | red | tint | log
open Argument

inductive attacks (relevant : Bool) : Graph Argument where
  | lighting : attacks relevant tint red
  | record : relevant = true → attacks relevant log tint

theorem reinstatement :
    Grounded (attacks false) tint ∧ ¬ Grounded (attacks false) red ∧
    Grounded (attacks true) log ∧ ¬ Grounded (attacks true) tint ∧
    Grounded (attacks true) red ∧ ¬ Defended (attacks true) (fun _ => False) red := by
  have light : Grounded (attacks false) tint := by
    apply (grounded_iff _ _).mpr
    intro _ h
    cases h with
    | record bad => contradiction
  have entry : Grounded (attacks true) log :=
    (grounded_iff _ _).mpr (fun _ h => by cases h)
  refine ⟨light, ?_, entry, ?_, ?_, ?_⟩
  · exact fun h => (grounded_admissible _).1 red h ⟨tint, light, .lighting⟩
  · exact fun h => (grounded_admissible _).1 tint h ⟨log, entry, .record rfl⟩
  · apply (grounded_iff _ _).mpr
    intro _ h
    cases h
    exact ⟨log, entry, .record rfl⟩
  · intro h
    obtain ⟨_, bad, _⟩ := h tint .lighting
    exact bad

end Lamp

namespace Road

/- Two accounts of a road closure dispute each other's explanation. Both
challenge an all-clear notice. The notice challenges a proposed detour.
Only the first two arguments give reasons for the claim “the road is closed”. -/
inductive Argument where
  | slide | flood | clear | detour
open Argument

inductive attacks : Graph Argument where
  | againstFlood : attacks slide flood
  | againstSlide : attacks flood slide
  | rocks : attacks slide clear
  | water : attacks flood clear
  | direct : attacks clear detour

def closure (a : Argument) := a = slide ∨ a = flood
def rockRoute (a : Argument) := a = slide ∨ a = detour
def waterRoute (a : Argument) := a = flood ∨ a = detour

theorem rock_stable : Stable attacks rockRoute := by
  constructor
  · rintro _ (rfl | rfl) ⟨_, rfl | rfl, attack⟩ <;> cases attack
  · intro a
    cases a with
    | slide => exact .inl (.inl rfl)
    | detour => exact .inl (.inr rfl)
    | flood => exact .inr ⟨slide, .inl rfl, .againstFlood⟩
    | clear => exact .inr ⟨slide, .inl rfl, .rocks⟩

theorem water_stable : Stable attacks waterRoute := by
  constructor
  · rintro _ (rfl | rfl) ⟨_, rfl | rfl, attack⟩ <;> cases attack
  · intro a
    cases a with
    | flood => exact .inl (.inl rfl)
    | detour => exact .inl (.inr rfl)
    | slide => exact .inr ⟨flood, .inl rfl, .againstSlide⟩
    | clear => exact .inr ⟨flood, .inl rfl, .water⟩

/-- The notice needs to defeat both critics. Their only attackers are
each other, so a defense would require a conflict within the position. -/
theorem no_clear {s : Position Argument} (h : Admissible attacks s) : ¬ s clear := by
  intro hc
  obtain ⟨_, hf, a⟩ := h.2 clear hc slide .rocks
  obtain ⟨_, hs, b⟩ := h.2 clear hc flood .water
  cases a
  cases b
  exact h.1 slide hs ⟨flood, hf, .againstSlide⟩

/-- Given an arbitrary preferred position, split classically on whether
it accepts the flood account. In its absence, maximality forces the slide. -/
theorem reasons : InEach attacks closure := by
  intro s h
  by_cases floodAccepted : s flood
  · exact ⟨flood, .inr rfl, floodAccepted⟩
  · have sub : Includes rockRoute s := by
      intro a ha
      cases a with
      | slide => exact .inl rfl
      | detour => exact .inr rfl
      | flood => exact (floodAccepted ha).elim
      | clear => exact (no_clear h.1 ha).elim
    exact ⟨slide, .inl rfl, h.2 _ (stable_preferred rock_stable).1 sub slide (.inl rfl)⟩

/-- Every argument has an attacker. Nothing can be defended from scratch. -/
theorem ungrounded (a : Argument) : ¬ Grounded attacks a := by
  intro h
  apply h (fun _ => False)
  intro x defended
  have attacker : ∃ y, attacks y x := by
    cases x with
    | slide => exact ⟨flood, .againstSlide⟩
    | flood => exact ⟨slide, .againstFlood⟩
    | clear => exact ⟨slide, .rocks⟩
    | detour => exact ⟨clear, .direct⟩
  obtain ⟨y, edge⟩ := attacker
  obtain ⟨_, bad, _⟩ := defended y edge
  exact bad

/-- Agreement on a closure can rest on different reasons. The detour itself
occurs in every preferred extension, beyond what grounded acceptance gives. -/
theorem rival_accounts :
    Credulous attacks slide ∧ Credulous attacks flood ∧
    InEach attacks closure ∧ ¬ CommonReason attacks closure ∧
    Skeptical attacks detour ∧ ¬ Grounded attacks detour := by
  have rocks := stable_preferred rock_stable
  have water := stable_preferred water_stable
  refine ⟨⟨_, rocks, .inl rfl⟩, ⟨_, water, .inl rfl⟩, reasons, ?_, ?_, ungrounded _⟩
  · rintro ⟨_, rfl | rfl, all⟩
    · have bad := all _ water
      cases bad <;> contradiction
    · have bad := all _ rocks
      cases bad <;> contradiction
  · intro s hs
    apply preferred_closed hs
    intro b attack
    cases attack
    obtain ⟨_, rfl | rfl, inSet⟩ := reasons s hs
    · exact ⟨slide, inSet, .rocks⟩
    · exact ⟨flood, inSet, .water⟩

end Road

namespace Cycle

/- Three arguments attack in a ring. A fourth, independent argument gives a
nonempty control. Switching off only the last attack opens the ring. -/
inductive Argument where
  | a | b | c | independent
open Argument

inductive attacks (closed : Bool) : Graph Argument where
  | first : attacks closed a b
  | second : attacks closed b c
  | last : closed = true → attacks closed c a

def alone (x : Argument) := x = independent
def alternating (x : Argument) := x ≠ b

/-- Accepting any member of the ring forces acceptance of its target as
the only possible defender. Conflict freedom then fails. -/
theorem only_independent {s : Position Argument} (h : Admissible (attacks true) s) :
    Includes alone s := by
  intro x hx
  cases x with
  | a =>
    obtain ⟨_, hy, edge⟩ := h.2 a hx c (.last rfl)
    cases edge
    exact (h.1 b hy ⟨a, hx, .first⟩).elim
  | b =>
    obtain ⟨_, hy, edge⟩ := h.2 b hx a .first
    cases edge
    exact (h.1 c hy ⟨b, hx, .second⟩).elim
  | c =>
    obtain ⟨_, hy, edge⟩ := h.2 c hx b .second
    cases edge
    exact (h.1 a hy ⟨c, hx, .last rfl⟩).elim
  | independent => exact rfl

theorem independent_preferred : Preferred (attacks true) alone := by
  refine ⟨⟨?_, ?_⟩, fun _ h _ => only_independent h⟩
  · rintro _ rfl ⟨_, _, edge⟩
    cases edge
  · rintro _ rfl _ edge
    cases edge

/-- A preferred extension survives, yet none is stable. Removing c's
attack on a restores stability with a, c and the independent argument. -/
theorem break_cycle :
    Preferred (attacks true) alone ∧
    (∀ s, Preferred (attacks true) s → ∀ x, s x ↔ alone x) ∧
    ¬ (∃ s, Stable (attacks true) s) ∧ Stable (attacks false) alternating := by
  refine ⟨independent_preferred, ?_, ?_, ?_, ?_⟩
  · intro s h x
    have sub := only_independent h.1
    exact ⟨sub x, h.2 _ independent_preferred.1 sub x⟩
  · rintro ⟨s, h⟩
    have sub := only_independent (stable_preferred h).1
    rcases h.2 a with inside | ⟨y, hy, edge⟩
    · exact Argument.noConfusion (sub a inside)
    · have eq : y = independent := sub y hy
      subst y
      cases edge
  · rintro x hx ⟨y, hy, edge⟩
    cases edge with
    | first => exact hx rfl
    | second => exact hy rfl
    | last bad => contradiction
  · intro x
    cases x with
    | b => exact .inr ⟨a, nofun, .first⟩
    | a | c | independent => exact .inl nofun

end Cycle

end Philosophy.Logic.Studies.Attack
