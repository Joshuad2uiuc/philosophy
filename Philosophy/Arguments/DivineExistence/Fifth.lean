module

public import Std

/-!
# René Descartes, Fifth Meditation (AT VII 65–68)

A modern modal reconstruction of one route from divine essence to existence.
The cogito of Meditation II concerns the present thinker's existence and
plays no part here. This reading uses Jonathan Bennett’s version of Meditation V.
https://www.earlymoderntexts.com/assets/pdfs/descartes1641.pdf#page=25

Descartes appeals to clear and distinct perception of a genuine nature.
Here clarity is a premise. We separate the claim that such an idea has a
possible instance from the claim that its features are essential to any
bearer. The possible-world semantics is a modern interpretation. No theorem establishes clarity.

Worlds are alternatives considered together, including the actual world.
Individuals can be identified across worlds. A domain member need not
exist at every world. Property names are distinct from their extensions.
-/

@[expose] public section
namespace Philosophy.Arguments.DivineExistence.Fifth

structure Model (W I F : Type) where
  actual : W
  existsAt : I → W → Prop
  holds : F → I → W → Prop
  perfection : F → Prop
  included : F → Prop
  necessaryExistence : F
  clear : Prop

variable {W I F : Type} (m : Model W I F)

-- The actual content of the idea may include features beyond perfections.
def supreme : Prop := ∀ f, m.perfection f → m.included f

def existencePerfect : Prop := m.perfection m.necessaryExistence

def semantics : Prop :=
  ∀ x w, m.holds m.necessaryExistence x w ↔ ∀ v, m.existsAt x v

def exemplifies (x : I) (w : W) : Prop :=
  m.existsAt x w ∧ ∀ f, m.included f → m.holds f x w

-- The contested premise gives a clearly grasped divine nature a possible bearer.
def realization : Prop := m.clear → ∃ w x, exemplifies m x w

-- A bearer keeps the features of this nature wherever that bearer exists.
def essential : Prop :=
  ∀ x w, exemplifies m x w → ∀ v, m.existsAt x v → exemplifies m x v

def actualInstance : Prop := ∃ x, exemplifies m x m.actual
def necessaryInstance : Prop := ∀ w, ∃ x, exemplifies m x w

theorem necessary_existence_included (all : supreme m) (perfect : existencePerfect m) :
    m.included m.necessaryExistence :=
  all m.necessaryExistence perfect

-- A conditional about possible bearers supplies no bearer on its own.
theorem exists_everywhere_of_exemplifies (meaning : semantics m) (all : supreme m)
    (perfect : existencePerfect m) {x : I} {w : W} (h : exemplifies m x w) :
    ∀ v, m.existsAt x v :=
  (meaning x w).mp (h.2 _ (necessary_existence_included m all perfect))

theorem common_bearer (meaning : semantics m) (all : supreme m)
    (perfect : existencePerfect m) (clear : m.clear) (bridge : realization m)
    (stable : essential m) : ∃ x, ∀ v, exemplifies m x v := by
  obtain ⟨w, x, h⟩ := bridge clear
  exact ⟨x, fun v => stable x w h v (exists_everywhere_of_exemplifies m meaning all perfect h v)⟩

-- This reading even yields a common witness, stronger than one per world.
theorem actual_and_necessary_instances (meaning : semantics m) (all : supreme m)
    (perfect : existencePerfect m) (clear : m.clear) (bridge : realization m)
    (stable : essential m) : actualInstance m ∧ necessaryInstance m := by
  obtain ⟨x, hx⟩ := common_bearer m meaning all perfect clear bridge stable
  exact ⟨⟨x, hx m.actual⟩, fun w => ⟨x, hx w⟩⟩

/- Two worlds, two candidate individuals, two qualities.
   false is the actual world. true names necessary existence as a quality,
   false names wisdom. The first individual (false) always exists.
   The second (true) may exist only in the other world. -/
def scene (eternal : Bool) (wise : Bool → Bool → Prop) (counts : Bool) :
    Model Bool Bool Bool where
  actual := false
  existsAt := fun x w => x = false ∨ w = true ∨ eternal = true
  holds := fun f x w => if f then x = false ∨ eternal = true else wise x w
  perfection := fun f => f = false ∨ counts = true
  included := fun f => f = false ∨ counts = true
  necessaryExistence := true
  clear := True

-- A genuine instance at both worlds and an individual that is not an instance.
def inhabited := scene false (fun x _ => x = false) true

theorem joint_model :
    semantics inhabited ∧ supreme inhabited ∧ existencePerfect inhabited ∧
    inhabited.clear ∧ realization inhabited ∧ essential inhabited ∧
    actualInstance inhabited ∧ necessaryInstance inhabited ∧
    ¬ exemplifies inhabited true true := by
  unfold semantics supreme existencePerfect realization essential actualInstance
    necessaryInstance exemplifies inhabited scene
  simp [Bool.forall_bool]

-- Each perfection has an instance, but the wise candidate is contingent
-- and the enduring candidate lacks wisdom. The idea has no joint bearer.
def divided := scene false (fun x w => x = true ∧ w = true) true

theorem countermodel_without_realization :
    semantics divided ∧ supreme divided ∧ existencePerfect divided ∧
    divided.clear ∧ essential divided ∧
    (∀ f, divided.perfection f → ∃ x w, divided.existsAt x w ∧ divided.holds f x w) ∧
    ¬ realization divided ∧ ¬ actualInstance divided ∧ ¬ necessaryInstance divided := by
  unfold semantics supreme existencePerfect essential realization actualInstance
    necessaryInstance exemplifies divided scene
  simp [Bool.forall_bool, Bool.exists_bool]

-- A possible instance endures, but is wise only at the other world.
def changing := scene true (fun x w => x = true ∧ w = true) true

theorem countermodel_without_essence :
    semantics changing ∧ supreme changing ∧ existencePerfect changing ∧
    changing.clear ∧ realization changing ∧ (∀ x w, changing.existsAt x w) ∧
    ¬ essential changing ∧ ¬ actualInstance changing ∧ ¬ necessaryInstance changing := by
  unfold semantics supreme existencePerfect realization essential actualInstance
    necessaryInstance exemplifies changing scene
  simp [Bool.forall_bool]

-- Wisdom is essential, but necessary existence no longer counts as a
-- perfection. The wise candidate exists only at the alternative world.
def contingent := scene false (fun x _ => x = true) false

theorem countermodel_without_existence_perfection :
    semantics contingent ∧ supreme contingent ∧ contingent.clear ∧
    realization contingent ∧ essential contingent ∧ ¬ existencePerfect contingent ∧
    ¬ actualInstance contingent ∧ ¬ necessaryInstance contingent := by
  unfold semantics supreme existencePerfect realization essential actualInstance
    necessaryInstance exemplifies contingent scene
  simp [Bool.forall_bool]

end Philosophy.Arguments.DivineExistence.Fifth
