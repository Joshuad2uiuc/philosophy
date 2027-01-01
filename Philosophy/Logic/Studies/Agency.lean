module

public import Init

/-!
# Seeing to it that an outcome holds

Following Segerberg, Meyer and Kracht, *The Logic of Action* §1.2, we
work at one moment. H ranges over histories through it. Each choice
function labels histories by the agent's move, so the histories with
the same label form a cell. Only labels actually realized count as moves.

Horty and Belnap (1995), pp. 592, 596, 603 and 636, motivate the tests
of conjunction, refraining and independence. All three settings below
are constructed illustrations. The interlocked switches deliberately
violate the independence condition for two distinct agents.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Agency

variable {H A B : Type}

/-- Historical necessity at the moment, regardless of the current history. -/
def Settled (p : H → Prop) : Prop := ∀ h, p h

/-- Chellas STIT. The move made on h guarantees p throughout its cell. -/
def Chellas (a : H → A) (p : H → Prop) (h : H) : Prop :=
  ∀ k, a k = a h → p k

/-- Deliberative STIT adds a history at the same moment where p fails. -/
def Deliberative (a : H → A) (p : H → Prop) (h : H) : Prop :=
  Chellas a p h ∧ ∃ k, ¬ p k

/-- Once a conjunction is guaranteed, deliberative agency for either
conjunct turns on the availability of a history falsifying that conjunct. -/
theorem project_right {a : H → A} {p q : H → Prop} {h : H}
    (made : Deliberative a (fun k => p k ∧ q k) h) :
    Deliberative a q h ↔ ∃ k, ¬ q k :=
  ⟨And.right, fun other => ⟨fun k same => (made.1 k same).2, other⟩⟩

namespace Depot

/-- The clerk routes the parcel east or west. Traffic further along the
route can still vary once the clerk has chosen. -/
structure History where
  east : Bool
  delayed : Bool

def eastbound (h : History) : Prop := h.east = true
def routed (h : History) : Prop := eastbound h ∨ h.east = false

/-- An instance of the failed projection principle in Horty and Belnap,
Figure 5. Being sent along some route was settled before the choice. -/
theorem route_choice (d : Bool) :
    let h : History := ⟨true, d⟩
    Deliberative History.east (fun k => eastbound k ∧ routed k) h ∧
    Deliberative History.east eastbound h ∧ Settled routed ∧
    Chellas History.east routed h ∧ ¬ Deliberative History.east routed h := by
  intro h
  have fixed : Settled routed := by
    rintro ⟨_ | _, _⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  have east : Deliberative History.east eastbound h :=
    ⟨fun _ same => same, ⟨false, d⟩, Bool.false_ne_true⟩
  have both : Deliberative History.east (fun k => eastbound k ∧ routed k) h :=
    ⟨fun k same => ⟨east.1 k same, fixed k⟩, ⟨false, d⟩, fun pair => Bool.false_ne_true pair.1⟩
  refine ⟨both, east, fixed, fun k _ => fixed k, ?_⟩
  intro agency
  obtain ⟨k, missed⟩ := (project_right both).mp agency
  exact missed (fixed k)

end Depot

/-- The agent sees to it that they do not see to it that p. -/
def Refrains (a : H → A) (p : H → Prop) : H → Prop :=
  Deliberative a (fun h => ¬ Deliberative a p h)

/-- A move that does not ensure p counts as refraining whenever a different
available move would ensure p in the deliberative sense. -/
theorem refrain_of_ability {a : H → A} {p : H → Prop} {h : H}
    (can : ∃ k, Deliberative a p k) (miss : ¬ Deliberative a p h) :
    Refrains a p h := by
  obtain ⟨k, able⟩ := can
  refine ⟨?_, k, fun no => no able⟩
  intro j same did
  exact miss ⟨fun t ht => did.1 t (ht.trans same.symm), did.2⟩

namespace Gate

structure History where
  manual : Bool
  timer : Bool

/-- Manual release overrides the timer. Power to that override is a
parameter fixed throughout the moment. The timer has a separate supply. -/
def opens (powered : Bool) (h : History) : Prop :=
  (bif h.manual then powered else h.timer) = true

/-- The gate opens on the timer. Leaving the timer in charge does not
guarantee either outcome. Only a working override makes this refraining
from ensuring an opening. -/
theorem timer_release (powered : Bool) :
    let h : History := ⟨false, true⟩
    opens powered h ∧
    ¬ Chellas History.manual (opens powered) h ∧
    ¬ Chellas History.manual (fun k => ¬ opens powered k) h ∧
    (Refrains History.manual (opens powered) h ↔ powered = true) := by
  intro h
  have miss : ¬ Chellas History.manual (opens powered) h :=
    fun guarantee => Bool.false_ne_true (guarantee ⟨false, false⟩ rfl)
  refine ⟨rfl, miss, fun closed => closed h rfl rfl, ?_⟩
  constructor
  · intro refrains
    obtain ⟨k, witness⟩ := refrains.2
    cases powered with
    | true => rfl
    | false =>
      exfalso
      apply witness
      intro did
      have opensWithTimerOff := did.1 ⟨k.manual, false⟩ rfl
      obtain ⟨_ | _, _⟩ := k <;> exact Bool.false_ne_true opensWithTimerOff
  · rintro rfl
    apply refrain_of_ability _ (fun did => miss did.1)
    refine ⟨⟨true, false⟩, ?_, ⟨false, false⟩, Bool.false_ne_true⟩
    intro k same
    change k.manual = true at same
    unfold opens
    rw [same]
    rfl

end Gate

/-- For two agents, every pair of available choices has a common history. -/
def Independent (a : H → A) (b : H → B) : Prop :=
  ∀ h k, ∃ t, a t = a h ∧ b t = b k

/-- Independence is equivalent to collapse of nested Chellas guarantees
to historical necessity, when every predicate on histories is admissible.
For the converse, test the set of histories whose second move is compatible
with the first move actually made. -/
theorem independent_iff (a : H → A) (b : H → B) :
    Independent a b ↔ ∀ (p : H → Prop) h, Chellas a (Chellas b p) h → Settled p := by
  constructor
  · intro independent p h nested k
    obtain ⟨t, first, second⟩ := independent h k
    exact nested t first k second.symm
  · intro collapse h k
    let compatible := fun y => ∃ t, a t = a h ∧ b t = b y
    exact collapse compatible h (fun t first y second => ⟨t, first, second.symm⟩) k

/-- An independent agent cannot make another guarantee p when that
guarantee could have failed. -/
theorem no_control {a : H → A} {b : H → B} (independent : Independent a b)
    (p : H → Prop) (h : H) : ¬ Deliberative a (Chellas b p) h := by
  rintro ⟨nested, k, fails⟩
  have all := (independent_iff a b).mp independent p h nested
  exact fails (fun t _ => all t)

namespace Switches

/-- Interlocking removes just the histories with different settings. -/
structure History (linked : Bool) where
  west : Bool
  east : Bool
  lock : linked = true → west = east

def green {linked : Bool} (h : History linked) : Prop := h.east = true

theorem separate : Independent (@History.west false) (@History.east false) :=
  fun h k => ⟨⟨h.west, k.east, fun bad => nomatch bad⟩, rfl, rfl⟩

/-- Both switches are on. The eastern operator guarantees green under
either policy. Western control of that guarantee requires interlocking. -/
theorem interlock (linked : Bool) :
    let h : History linked := ⟨true, true, fun _ => rfl⟩
    Deliberative History.east green h ∧
    (Deliberative History.west (Chellas History.east green) h ↔ linked = true) ∧
    (Independent (@History.west linked) (@History.east linked) ↔ linked = false) := by
  intro h
  let off : History linked := ⟨false, false, fun _ => rfl⟩
  have control (on : linked = true) :
      Deliberative History.west (Chellas History.east green) h := by
    refine ⟨?_, off, fun sees => Bool.false_ne_true (sees off rfl)⟩
    intro k same t matchEast
    exact matchEast.trans ((k.lock on).symm.trans same)
  refine ⟨⟨fun _ same => same, off, Bool.false_ne_true⟩, ⟨?_, control⟩, ?_⟩
  · cases linked with
    | true => exact fun _ => rfl
    | false => exact fun d => False.elim (no_control separate green _ d)
  · constructor
    · intro ind
      cases linked with
      | false => rfl
      | true => exact False.elim (no_control ind green _ (control rfl))
    · rintro rfl
      exact separate

end Switches
end Philosophy.Logic.Studies.Agency
