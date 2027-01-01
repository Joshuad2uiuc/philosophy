module

public import Philosophy.Arguments.FunctionArgument.Reconstruction

/-!
# Aristotle — The function argument

Reason emerges from the comparison with nutrition and perception as a basis for judging a whole
life.
-/

@[expose] public section
namespace Philosophy.Arguments.FunctionArgument

namespace Comparison
open Reconstruction Kind Mode

-- Any further comparison classes enter by the capacities they share.
variable {A D : Type}
def earth (has : Kind → A → Prop) (a : A) := Special has a
def allLiving (has : Kind → A → Prop) (also : D → A → Prop) (a : A) :=
  Special has a ∧ ∀ d, ¬ also d a

theorem extension (has : Kind → A → Prop) (also : D → A → Prop) :
    (∀ a, earth has a ↔ allLiving has also a) ↔
      ∀ a, Special has a → ∀ d, ¬ also d a := by
  exact ⟨fun eq a h => ((eq a).mp h).2,
    fun h a => ⟨fun s => ⟨s,h a s⟩, And.left⟩⟩

theorem core (has : Kind → Mode → Prop) (also : D → Mode → Prop)
    (grow : has plant nutrition) (feel : has beast perception)
    (think : has human reason) (alone : ¬has plant reason ∧ ¬has beast reason) (m : Mode) :
    (earth has m ↔ m = reason) ∧
    (allLiving has also m ↔ m = reason ∧ ∀ d, ¬ also d reason) := by
  have h := elimination has grow feel think alone m
  exact ⟨h,fun ⟨s,g⟩ => ⟨h.mp s,h.mp s ▸ g⟩,fun ⟨eq,g⟩ => ⟨h.mpr eq,eq.symm ▸ g⟩⟩

-- Two different questions for every ability. Which beings share it?
-- Can this organize the choice of ends and the direction of ordinary means?
structure Power where
  humanUse : Bool
  plants : Bool
  animals : Bool
  divine : Bool
  ends : Bool
  means : Bool
  deriving DecidableEq

structure Rule where
  beyond : Bool
  whole : Bool

def admissible (r : Rule) (p : Power) :=
  p.humanUse = true ∧ p.plants = false ∧ p.animals = false ∧
  (r.beyond = true → p.divine = false) ∧
  (r.whole = true → p.ends = true ∧ p.means = true)

def terrestrial : Rule := ⟨false,false⟩
def exhaustive : Rule := ⟨true,false⟩
def food (r : Rule) := ∀ p, p.plants = true → p.animals = true →
  p.humanUse = true → admissible r p
def sight (r : Rule) := ∀ p, p.plants = false → p.animals = true →
  p.humanUse = true → admissible r p
def reasonLife (r : Rule) := admissible r ⟨true,false,false,false,true,true⟩
def craft (r : Rule) := ∀ p, p.humanUse = true → p.plants = false →
  p.animals = false → p.divine = false → ¬ (p.ends = true ∧ p.means = true) → admissible r p

inductive Life where | practical | speculative
  deriving DecidableEq
open Life
def abilities (shared : Bool) : Life → Power
  | practical => ⟨true,false,false,false,true,true⟩
  | speculative => ⟨true,false,false,shared,true,true⟩
def eligible (r : Rule) (x : Life) := admissible r (abilities true x)
def sole (r : Rule) := ∃ x, ∀ y, admissible r (abilities false y) ↔ y = x

-- A strict comparison must put every eligible life ahead of an
-- ineligible one. Distinctiveness gives no other ordering requirement.
def qualifies (r : Rule) (w : Life → Life → Prop) :=
  (∀ x, ¬ w x x) ∧ (∀ x y z, w x y → w y z → w x z) ∧
  ∀ x y, eligible r x → ¬ eligible r y → w x y
def superior (r : Rule) :=
  ∀ w, qualifies r w → w speculative practical
def civicFirst (x y : Life) := x = practical ∧ y = speculative
def studyFirst (x y : Life) := x = speculative ∧ y = practical

theorem baseline (r : Rule) :
    ¬ food r ∧ ¬ sight r ∧ reasonLife r ∧ ¬ sole r ∧ eligible r practical := by
  refine ⟨fun h => ?_,fun h => ?_,?_,?_,?_⟩
  · cases (h ⟨true,true,true,false,true,true⟩ rfl rfl rfl).2.1
  · cases (h ⟨true,false,true,false,true,true⟩ rfl rfl rfl).2.2.1
  · simp [reasonLife,admissible]
  · rintro ⟨x,h⟩
    have a := (h practical).mp (by simp [admissible,abilities])
    have b := (h speculative).mp (by simp [admissible,abilities])
    cases a.trans b.symm
  simp [eligible,admissible,abilities]

theorem rank_free (r : Rule) : qualifies r civicFirst ∧ ¬ superior r := by
  have yes := (baseline r).2.2.2.2
  have h : qualifies r civicFirst := by
    unfold qualifies civicFirst
    grind [Life]
  exact ⟨h,fun t => by cases (t _ h).1⟩

theorem craft_iff (r : Rule) : craft r ↔ r.whole = false := by
  constructor
  · intro h
    have g := h ⟨true,false,false,false,false,true⟩ rfl rfl rfl rfl (by simp)
    simp [admissible] at g
    exact g
  intro h p a b c d _
  simp [admissible,h,a,b,c,d]

theorem first :
    ¬ food terrestrial ∧ ¬ sight terrestrial ∧ reasonLife terrestrial ∧
    ¬ sole terrestrial ∧ craft terrestrial ∧ eligible terrestrial practical ∧
    eligible terrestrial speculative ∧ ¬ superior terrestrial := by
  obtain ⟨a,b,c,d,e⟩ := baseline terrestrial
  exact ⟨a,b,c,d,(craft_iff _).2 rfl,e,by simp [eligible,terrestrial,abilities,admissible],
    (rank_free _).2⟩

theorem second :
    ¬ food exhaustive ∧ ¬ sight exhaustive ∧ reasonLife exhaustive ∧
    ¬ sole exhaustive ∧ craft exhaustive ∧ eligible exhaustive practical ∧
    ¬ eligible exhaustive speculative ∧ ¬ superior exhaustive := by
  obtain ⟨a,b,c,d,e⟩ := baseline exhaustive
  exact ⟨a,b,c,d,(craft_iff _).2 rfl,e,by simp [eligible,exhaustive,abilities,admissible],
    (rank_free _).2⟩

def organizing : Rule := ⟨false,true⟩
def exclusive : Rule := ⟨true,true⟩
theorem study_iff (r : Rule) : eligible r speculative ↔ r.beyond = false := by
  simp [eligible,abilities,admissible]

theorem third :
    ¬ food organizing ∧ ¬ sight organizing ∧ reasonLife organizing ∧
    ¬ sole organizing ∧ ¬ craft organizing ∧ eligible organizing practical ∧
    eligible organizing speculative ∧ ¬ superior organizing := by
  obtain ⟨a,b,c,d,e⟩ := baseline organizing
  exact ⟨a,b,c,d,(fun k => by cases (craft_iff _).mp k),e,(study_iff _).2 rfl,(rank_free _).2⟩

theorem fourth :
    ¬ food exclusive ∧ ¬ sight exclusive ∧ reasonLife exclusive ∧
    ¬ sole exclusive ∧ ¬ craft exclusive ∧ eligible exclusive practical ∧
    ¬ eligible exclusive speculative ∧ ¬ superior exclusive := by
  obtain ⟨a,b,c,d,e⟩ := baseline exclusive
  exact ⟨a,b,c,d,(fun k => by cases (craft_iff _).mp k),e,
    (fun k => by cases (study_iff _).mp k),(rank_free _).2⟩

-- A conjunctive profile requires both powers. Capacity to direct
-- each domain through the conjunction remains a separate premise.
def combine (p q : Power) (ends means : Bool) : Power :=
  ⟨p.humanUse && q.humanUse,p.plants && q.plants,p.animals && q.animals,
   p.divine && q.divine,ends,means⟩

theorem joined (r : Rule) (e m : Bool) :
    admissible r (combine (abilities true speculative) (abilities true practical) e m) ↔
    (r.whole = true → e = true ∧ m = true) := by
  simp [combine,abilities,admissible]

theorem two_ways (r : Rule) :
    (∀ x, admissible r (abilities false x)) ∧
    ¬ admissible exclusive (abilities true speculative) ∧
    admissible exclusive (combine (abilities true speculative) (abilities true practical) true true) ∧
    ¬ admissible exclusive (combine (abilities true speculative) (abilities true practical) true false) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    cases x <;> simp [admissible,abilities]
  · simp [admissible,abilities,exclusive]
  · simp [joined]
  simp [joined,exclusive]

-- Supply an additional preference for a life resembling divine activity
-- whenever both lives have already qualified.
def likeness (r : Rule) (w : Life → Life → Prop) :=
  ∀ x y, eligible r x → eligible r y → (abilities true x).divine = true →
    (abilities true y).divine = false → w x y

theorem receiver (r : Rule) :
    (∃ w, qualifies r w ∧ likeness r w ∧ w speculative practical) ↔
    eligible r speculative := by
  constructor
  · rintro ⟨w,h,_,k⟩
    exact Classical.byContradiction fun no =>
      h.1 _ (h.2.1 _ _ _ k (h.2.2 _ _ (baseline r).2.2.2.2 no))
  intro s
  have a := (baseline r).2.2.2.2
  refine ⟨studyFirst,?_,?_,rfl,rfl⟩
  · unfold qualifies studyFirst
    grind [Life]
  intro x y _ _ h k
  cases x <;> cases y <;> simp_all [studyFirst,abilities]

theorem support (r : Rule) (s : eligible r speculative) :
    ¬ superior r ∧ ∀ w, qualifies r w → likeness r w → w speculative practical :=
  ⟨(rank_free r).2,fun _ _ h => h _ _ s (baseline r).2.2.2.2 rfl rfl⟩

def asCareer (x : Life) : Power :=
  match x with
  | practical => abilities true practical
  | speculative => combine (abilities true speculative) (abilities true practical) true true

-- The whole-life comparison no longer sees divine resemblance.
-- A separate comparison of the characteristic component still sees it.
def prefersSimilar (p : Life → Power) (w : Life → Life → Prop) :=
  ∀ x y, (p x).divine = true → (p y).divine = false → w x y

theorem parts :
    (∀ x, admissible exclusive (asCareer x)) ∧
    prefersSimilar asCareer civicFirst ∧ ¬ prefersSimilar (abilities true) civicFirst ∧
    prefersSimilar (abilities true) studyFirst ∧
    (∀ w, prefersSimilar (abilities true) w → w speculative practical) := by
  refine ⟨?_,?_,?_,?_,fun _ h => h _ _ rfl rfl⟩
  · intro x
    cases x <;> simp [asCareer,abilities,combine,admissible,exclusive]
  · intro x y
    cases x <;> simp [asCareer,abilities,combine]
  · intro h
    cases (h speculative practical rfl rfl).1
  intro x y
  cases x <;> cases y <;> simp [abilities,studyFirst]

-- The old complete-life conclusion still requires welfare and attainability.
theorem remaining {L T : Type} {r : Record L T} {m : Mode} {S : L → Prop}
    {w : L → L → Prop} {x : L} (h : earth Lives.repertoire m)
    (attain : Attainable r m S) (better : Promotes r m w) (best : Best w S x) :
    Complete r reason x :=
  ergon Lives.repertoire trivial trivial trivial ⟨id,id⟩ h attain better best
end Comparison

end Philosophy.Arguments.FunctionArgument
end
