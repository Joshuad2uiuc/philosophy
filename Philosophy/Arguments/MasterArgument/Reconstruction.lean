module

public import Std

/-!
# Berkeley — The Master Argument

If you must think of a tree to imagine it, must someone also think of it inside the scene you
imagine?
-/

@[expose] public section
namespace Philosophy.Arguments.MasterArgument

namespace Reconstruction

/- Focus on one proposed sensible object, for instance the tree in the
   park. Different frames may be used for different objects. The minds,
   situations and available observational features are arbitrary. -/

structure Frame (W Mind : Type) where
  present : W → Prop
  attends : W → Mind → Prop

variable {W Mind F : Type}

def Seen (m : Frame W Mind) (w : W) := ∃ a, m.attends w a
def Alone (m : Frame W Mind) (w : W) := m.present w ∧ ¬ Seen m w
def Ideal (m : Frame W Mind) := ∀ w, m.present w → Seen m w

/-- An act at here presents the object. The depicted alternatives may
    differ from here. Nonemptiness excludes vacuous representations. -/
structure Act (m : Frame W Mind) where
  here : W
  thinker : Mind
  thought : m.attends here thinker
  depicts : W → Prop
  possible : ∃ w, depicts w
  includesTree : ∀ w, depicts w → m.present w

def Says {m : Frame W Mind} (d : Act m) (p : W → Prop) :=
  ∀ w, d.depicts w → p w

def Omits {m : Frame W Mind} (d : Act m) :=
  ¬ ∃ a, Says d (fun w => m.attends w a)

variable {m : Frame W Mind}

theorem act_constraint (d : Act m) : ¬ Alone m d.here :=
  fun h => h.2 ⟨d.thinker, d.thought⟩

theorem explicit_absence (d : Act m) :
    Says d (Alone m) ↔ ¬ ∃ w, d.depicts w ∧ Seen m w := by
  constructor
  · rintro h ⟨w, hw, seen⟩
    exact (h w hw).2 seen
  · intro h w hw
    exact ⟨d.includesTree w hw, fun seen => h ⟨w, hw, seen⟩⟩

theorem absence_omits (d : Act m) (h : Says d (Alone m)) : Omits d := by
  obtain ⟨w, hw⟩ := d.possible
  rintro ⟨a, ha⟩
  exact (h w hw).2 ⟨a, ha w hw⟩

theorem actuality_blocks (d : Act m) (inside : d.depicts d.here) :
    ¬ Says d (Alone m) :=
  fun h => act_constraint d (h d.here inside)

/-- An admissible description is evaluated with the object present.
    A blank description does not automatically describe the object as alone. -/
def NoDescription (m : Frame W Mind) (L : (W → Prop) → Prop) :=
  ∀ p, L p → (∃ w, m.present w ∧ p w) →
    ¬ ∀ w, m.present w → p w → Alone m w

def Realizes (d : Act m) (p : W → Prop) :=
  ∀ u, d.depicts u ↔ m.present u ∧ p u

/-- Once an attended instance is available, every coherent description
    defines an abstract act by restricting to its satisfying alternatives.
    This is a semantic representation, not a psychological ability claim. -/
theorem acts_iff {w : W} {a : Mind} (watch : m.attends w a) (L : (W → Prop) → Prop) :
    NoDescription m L ↔
      ∀ d : Act m, (∃ p, L p ∧ Realizes d p) → ¬ Says d (Alone m) := by
  constructor
  · rintro ban d ⟨p, hp, realizes⟩ h
    obtain ⟨u, hu⟩ := d.possible
    exact ban p hp ⟨u, (realizes u).mp hu⟩
      (fun v hv pv => h v ((realizes v).mpr ⟨hv, pv⟩))
  · intro noAct p hp someWorld h
    let d : Act m := ⟨w, a, watch, fun v => m.present v ∧ p v, someWorld, fun _ t => t.1⟩
    exact noAct d ⟨p, hp, fun _ => Iff.rfl⟩ (fun u hu => h u hu.1 hu.2)

/-- The language can isolate every proposed case of the object's presence. -/
def Separates (m : Frame W Mind) (L : (W → Prop) → Prop) :=
  ∀ w, m.present w → ∃ p, L p ∧ p w ∧ ∀ u, m.present u → p u → u = w

theorem representation_bridge {L : (W → Prop) → Prop} (rich : Separates m L) :
    NoDescription m L ↔ Ideal m := by
  constructor
  · intro h w hw
    obtain ⟨p, hp, holds, unique⟩ := rich w hw
    apply Classical.byContradiction
    intro absent
    apply h p hp ⟨w, hw, holds⟩
    intro u hu pu
    exact ⟨hu, (unique u hu pu).symm ▸ absent⟩
  · rintro h p _ ⟨w, hw, pw⟩ alone
    exact (alone w hw pw).2 (h w hw)

/-- A positive sensory vocabulary can specify features together or as
    alternatives. It contains no unrestricted negation or quantification. -/
inductive Picture (F : Type) where
  | blank
  | mark (f : F)
  | both (p q : Picture F)
  | either (p q : Picture F)

variable (hasFeature : W → F → Prop)
open Picture

def depicts : Picture F → W → Prop
  | blank, _ => True
  | mark f, w => hasFeature w f
  | both p q, w => depicts p w ∧ depicts q w
  | either p q, w => depicts p w ∨ depicts q w

def Sensory (p : W → Prop) := ∃ d : Picture F, p = depicts hasFeature d
def Matches (w : W) (fs : List F) := ∀ f, f ∈ fs → hasFeature w f

def sketch : List F → Picture F
  | [] => blank
  | f :: fs => both (mark f) (sketch fs)

theorem sketch_iff (w : W) (fs : List F) :
    depicts hasFeature (sketch fs) w ↔ Matches hasFeature w fs := by
  induction fs with
  | nil => simp [Matches, sketch, depicts]
  | cons f fs ih =>
    rw [sketch, depicts, depicts, ih]
    simp [Matches]

/-- Extract only the finitely many positive features needed for truth
    here, following the true branch of each disjunction. -/
theorem finite_support (d : Picture F) (w : W) (h : depicts hasFeature d w) :
    ∃ fs : List F, Matches hasFeature w fs ∧
      ∀ u, Matches hasFeature u fs → depicts hasFeature d u := by
  induction d with
  | blank => exact ⟨[], by simp [Matches], fun _ _ => True.intro⟩
  | mark f => exact ⟨[f], by simpa [Matches, depicts] using h, fun _ e => e f (.head _)⟩
  | both p q i j =>
    obtain ⟨xs, x, a⟩ := i h.1
    obtain ⟨ys, y, b⟩ := j h.2
    refine ⟨xs ++ ys, ?_, ?_⟩
    · intro f mem
      exact (List.mem_append.mp mem).elim (x f) (y f)
    · intro u hu
      exact ⟨a u (fun f hf => hu f (List.mem_append_left _ hf)),
        b u (fun f hf => hu f (List.mem_append_right _ hf))⟩
  | either p q i j =>
    rcases h with left | right
    · obtain ⟨xs, x, a⟩ := i left
      exact ⟨xs, x, fun u hu => Or.inl (a u hu)⟩
    · obtain ⟨ys, y, b⟩ := j right
      exact ⟨ys, y, fun u hu => Or.inr (b u hu)⟩

def ObservableCopies (m : Frame W Mind) :=
  ∀ w, m.present w → ∀ fs : List F, Matches hasFeature w fs →
    ∃ u, m.present u ∧ Seen m u ∧ Matches hasFeature u fs

theorem sensory_iff :
    NoDescription m (Sensory hasFeature) ↔ ObservableCopies hasFeature m := by
  constructor
  · intro ban w hw fs fits
    apply Classical.byContradiction
    intro noneFits
    apply ban _ ⟨sketch fs, rfl⟩ ⟨w, hw, (sketch_iff hasFeature w fs).mpr fits⟩
    intro u hu h
    exact ⟨hu, fun seen => noneFits ⟨u, hu, seen, (sketch_iff hasFeature u fs).mp h⟩⟩
  · rintro copies _ ⟨d, rfl⟩ ⟨w, hw, h⟩ alone
    obtain ⟨fs, xs, stable⟩ := finite_support hasFeature d w h
    obtain ⟨u, hu, seen, ys⟩ := copies w hw fs xs
    exact (alone u hu (stable u ys)).2 seen

/-- Even an explicit negative description such as "no one attends"
    suffices to cross the gap from expressibility to the universal thesis. -/
theorem with_absence_test :
    NoDescription m (fun p => Sensory hasFeature p ∨ p = fun w => ¬ Seen m w) ↔
      Ideal m := by
  constructor
  · intro ban w hw
    apply Classical.byContradiction
    intro hn
    exact ban _ (Or.inr rfl) ⟨w, hw, hn⟩ (fun _ h n => ⟨h, n⟩)
  · rintro h p _ ⟨w, hw, hp⟩ alone
    exact (alone w hw hp).2 (h w hw)

/- Park. True indexes the act of looking, false the unattended scene.
   Both have the same tree, the same visible features and the same mind
   available. The difference concerns whether that mind attends. -/

def park : Frame Bool Unit := ⟨fun _ => True, fun w _ => w = true⟩
def leaves (_ : Bool) (red : Bool) := red = false
def positive : Act park :=
  ⟨true, (), rfl, fun _ => True, ⟨true, True.intro⟩, fun _ _ => True.intro⟩
def explicit : Act park :=
  ⟨true, (), rfl, fun w => w = false, ⟨false, rfl⟩, fun _ _ => True.intro⟩

theorem park_acts :
    Omits positive ∧ ¬ Says positive (Alone park) ∧
    Says explicit (Alone park) ∧ ¬ Alone park explicit.here := by
  refine ⟨?_, actuality_blocks positive True.intro, ?_, act_constraint explicit⟩
  · rintro ⟨a, h⟩
    exact Bool.noConfusion (h false True.intro)
  · rintro _ rfl
    exact ⟨True.intro, fun ⟨_, h⟩ => Bool.noConfusion h⟩

theorem park_gap :
    NoDescription park (Sensory leaves) ∧ ¬ Ideal park ∧
    ¬ Separates park (Sensory leaves) ∧
    ¬ NoDescription park (fun p => Sensory leaves p ∨ p = fun w => ¬ Seen park w) := by
  have copy : NoDescription park (Sensory leaves) :=
    (sensory_iff leaves).mpr (fun _ _ _ h => ⟨true, True.intro, ⟨(), rfl⟩, h⟩)
  have gap : ¬ Ideal park := fun h => (h false True.intro).elim (fun _ => Bool.noConfusion)
  exact ⟨copy, gap, fun h => gap ((representation_bridge h).mp copy),
    fun h => gap ((with_absence_test leaves).mp h)⟩

/-- Every scene has a witness although no one observer is specified. -/
def shifts : Frame Bool Bool := ⟨fun _ => True, fun w a => w = a⟩
def rotation : Act shifts :=
  ⟨true, true, rfl, fun _ => True, ⟨true, True.intro⟩, fun _ _ => True.intro⟩

theorem changing_observers :
    Ideal shifts ∧ Omits rotation ∧ Says rotation (Seen shifts) ∧
    NoDescription shifts (fun _ => True) := by
  have all : Ideal shifts := fun w _ => ⟨w, rfl⟩
  have rich : Separates shifts (fun _ => True) :=
    fun w _ => ⟨fun u => u = w, True.intro, rfl, fun _ _ h => h⟩
  refine ⟨all, ?_, fun w _ => all w True.intro, (representation_bridge rich).mpr all⟩
  rintro ⟨a, h⟩
  exact Bool.noConfusion ((h false True.intro).trans (h true True.intro).symm)

/-- An unperceived instance with infinitely many features. For every
    finite list there is a different possible observed approximation. -/
def limitFrame : Frame (Option Nat) Unit :=
  ⟨fun _ => True, fun w _ => ∃ k, w = some k⟩

def marks : Option Nat → Nat → Prop
  | none, _ => True
  | some k, n => n ≤ k

theorem finite_without_total :
    NoDescription limitFrame (Sensory marks) ∧
    ¬ ∃ w, Seen limitFrame w ∧ ∀ n, marks w n := by
  constructor
  · apply (sensory_iff marks).mpr
    intro _ _ fs ignored
    clear ignored
    refine ⟨some fs.sum, True.intro, ⟨(), fs.sum, rfl⟩, ?_⟩
    intro n hn
    change n ≤ fs.sum
    induction fs with
    | nil => cases hn
    | cons a xs i =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hn with h | h
      · omega
      · have := i h
        omega
  · rintro ⟨w, ⟨_, k, rfl⟩, all⟩
    have bad : k + 1 ≤ k := all (k + 1)
    omega

end Reconstruction

end Philosophy.Arguments.MasterArgument
end
