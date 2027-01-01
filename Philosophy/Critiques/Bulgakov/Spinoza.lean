module

public import Philosophy.Critiques.Bulgakov.Judgment

/-!
# What sort of subject does intellectual love require?

Bulgakov, *The Tragedy of Philosophy*, I.2.C, Russian edition (Nauka,
1993), pp. 375–376. He acknowledges the qualification of the divine
activity through the human mind and insists that love requires a personal
center. The denial of divine personality below is his reading of Spinoza.

Spinoza, *Ethics*, Ip17 scholium, Ip31, IIp1, Vp17 with corollary,
Vp35–36 with proof. Thought is an attribute. Actual intellect and love
are modes. Vp36 relates a human expression of intellectual love to the
infinite activity as a part. Its proof also ascribes this very act to
God insofar as expressed through the human mind. We record that second
attribution explicitly below. Vp17 concerns passions.

Our reconstruction indexes each activity by a single bearer at its own
level of description. The two indices mark substance and a finite mode,
not two substances. We test whether a personal bearer for a finite
expression forces personality at the encompassing level. This is a
fragment of the attributions, without a general account of Spinoza's
metaphysics or an identification of his substance with mere existence.
-/

@[expose] public section
namespace Philosophy.Critiques.Bulgakov.Spinoza

inductive Bearer where
  | divine | finite
  deriving DecidableEq

inductive Act where
  | whole | expression | passion
  deriving DecidableEq

open Bearer Act

structure Model where
  owner : Act → Bearer
  intellectual : Act → Prop
  passive : Act → Prop
  part : Act → Act → Prop
  personal : Bearer → Prop

/-- A weak requirement of a bearer is built into the type of owner.
Treating the finite bearer as personal grants a further concession to
the critic. It makes the upward inference especially favorable. -/
structure Claims (m : Model) : Prop where
  wholeOwner : m.owner whole = divine
  humanOwner : m.owner expression = finite
  wholeLove : m.intellectual whole
  humanLove : m.intellectual expression
  qualified : m.part expression whole
  noDivinePassion : ∀ a, m.passive a → m.owner a ≠ divine
  humanPersonal : m.personal finite

/-- A bare assertion that an activity has a bearer forgets which one. -/
def occupied (m : Model) (a : Act) : Prop := ∃ x, m.owner a = x

theorem bare_being (m : Model) (h : Claims m) :
    (∀ a, occupied m a) ∧
    ¬ Recovers (occupied m) m.owner ∧
    ¬ Recovers (fun a => (occupied m a, m.intellectual a)) m.owner := by
  have live : ∀ a, occupied m a := fun a => ⟨_, rfl⟩
  have diff : m.owner whole ≠ m.owner expression := by
    rw [h.wholeOwner, h.humanOwner]
    decide
  have eq := propext (iff_of_true (live whole) (live expression))
  exact ⟨live, no_recovery whole expression eq diff,
    no_recovery whole expression
      (by rw [eq, propext (iff_of_true h.wholeLove h.humanLove)]) diff⟩

/-- For each intellectual love there is a personal bearer of that act
or of a constituent intellectual expression. -/
def PersonalExpression (m : Model) : Prop :=
  ∀ a, m.intellectual a →
    ∃ b, (b = a ∨ m.part b a) ∧ m.intellectual b ∧ m.personal (m.owner b)

/-- Stronger reading of the personal requirement on p. 375. -/
def PersonalLover (m : Model) : Prop :=
  ∀ a, m.intellectual a → m.personal (m.owner a)

/-- A sufficient rule for moving from personal expression to personal
ownership of the encompassing activity in the general argument. -/
def Upward (m : Model) : Prop :=
  ∀ a b, m.intellectual a → m.intellectual b → m.part b a →
    m.personal (m.owner b) → m.personal (m.owner a)

theorem transfer (m : Model) (weak : PersonalExpression m) (up : Upward m) :
    PersonalLover m := by
  intro a ha
  obtain ⟨b, rel, hb, person⟩ := weak a ha
  rcases rel with rfl | part
  · exact person
  · exact up a b ha hb part person

/-- With exactly two bearer roles and the finite role already personal,
upward transfer is as strong as the contested conclusion. The forward
proof uses the specified part in Vp36, without a general assumption of
personal expression. The converse relies on the exhaustive two roles. -/
theorem personality_equivalences (m : Model) (h : Claims m) :
    (Upward m ↔ m.personal divine) ∧
    (PersonalLover m ↔ m.personal divine) ∧
    (Upward m ↔ PersonalLover m) := by
  have strongUp : PersonalLover m → Upward m :=
    fun strong a _ ha _ _ _ => strong a ha
  have upDivine : Upward m → m.personal divine := by
    intro up
    have human : m.personal (m.owner expression) := h.humanOwner.symm ▸ h.humanPersonal
    rw [← h.wholeOwner]
    exact up whole expression h.wholeLove h.humanLove h.qualified human
  have divineStrong : m.personal divine → PersonalLover m := by
    intro person a _
    cases m.owner a
    · exact person
    · exact h.humanPersonal
  exact ⟨⟨upDivine, fun h => strongUp (divineStrong h)⟩,
    ⟨fun h => upDivine (strongUp h), divineStrong⟩,
    ⟨fun h => divineStrong (upDivine h), strongUp⟩⟩

/-- Personality at the divine level is varied while all attributions,
including the human passion, remain fixed. -/
def reading (divinePerson : Bool) : Model where
  owner a := if a = whole then divine else finite
  intellectual a := a ≠ passion
  passive a := a = passion
  part b a := b = expression ∧ a = whole
  personal x := x = finite ∨ divinePerson = true

theorem claims_reading (d : Bool) : Claims (reading d) := by
  refine ⟨rfl, rfl, by simp [reading], by simp [reading], ⟨rfl, rfl⟩, ?_, Or.inl rfl⟩
  intro a ha
  change a = passion at ha
  subst a
  simp [reading]

/-- In this model, being a proper expression of the whole or bearing
a passion suffices to distinguish the finite activities. The absence
of divine passions coexists with intellectual love and a live passion. -/
theorem participation :
    let m := reading false
    Claims m ∧ m.passive passion ∧ PersonalExpression m ∧
    ¬ m.personal divine ∧ ¬ Upward m ∧
    Recovers (fun a => (m.part a whole, m.passive a)) m.owner := by
  intro m
  refine ⟨claims_reading false, rfl, ?_, by simp [m, reading], ?_, ?_⟩
  · intro a ha
    refine ⟨expression, ?_, (claims_reading false).humanLove, Or.inl rfl⟩
    cases a
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact False.elim (ha rfl)
  · intro up
    have bad := up whole expression (claims_reading false).wholeLove
      (claims_reading false).humanLove ⟨rfl, rfl⟩ (Or.inl rfl)
    exact (show ¬ m.personal (m.owner whole) by simp [m, reading]) bad
  · classical
    refine ⟨fun x => if x.1 ∨ x.2 then finite else divine, ?_⟩
    intro a
    cases a <;> simp [m, reading]

/-- A second kind of attribution for Vp36. The same act a is attributed
to x insofar as x is expressed through y. This qualification is additional
data and leaves the direct owner at the level of the act unchanged. -/
abbrev Through := Act → Bearer → Bearer → Prop

/-- In this fragment a qualified attribution must respect the part and
the whole. This direction alone cannot require a qualified attribution. -/
def RespectsParts (m : Model) (q : Through) : Prop :=
  ∀ a x y, q a x y → m.owner a = y ∧ m.intellectual a ∧
    ∃ w, m.part a w ∧ m.owner w = x ∧ m.intellectual w

def throughMind : Through :=
  fun a x y => a = expression ∧ x = divine ∧ y = finite

/-- Add the qualified attribution in Vp36 to any model of the selected
claims. Removing it would still respect the part relation. -/
theorem qualification_compatible (m : Model) (h : Claims m) :
    RespectsParts m throughMind ∧ throughMind expression divine finite ∧
    (∃ q, RespectsParts m q ∧ ¬ q expression divine finite) := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ⟨fun _ _ _ => False, fun _ _ _ bad => bad.elim, id⟩⟩
  rintro a x y ⟨rfl, rfl, rfl⟩
  exact ⟨h.humanOwner, h.humanLove, whole, h.qualified, h.wholeOwner, h.wholeLove⟩

/-- The human act can also be God's through that mind. Every expression
used for the qualification has a personal bearer. Unqualified divine
personality and divine ownership at the local level still fail here. -/
theorem qualified_attribution :
    let m := reading false
    Claims m ∧ RespectsParts m throughMind ∧
    m.owner expression = finite ∧ throughMind expression divine finite ∧
    (∀ a x y, throughMind a x y → m.personal y) ∧
    m.owner expression ≠ divine ∧ ¬ m.personal divine ∧ ¬ PersonalLover m := by
  intro m
  have h : Claims m := claims_reading false
  have impersonal : ¬ m.personal divine := participation.2.2.2.1
  refine ⟨h, (qualification_compatible m h).1, h.humanOwner, ⟨rfl, rfl, rfl⟩, ?_,
    by rw [h.humanOwner]; decide, impersonal,
    fun strong => impersonal ((personality_equivalences m h).2.1.mp strong)⟩
  rintro a x y ⟨_, _, rfl⟩
  exact h.humanPersonal

/-- The clash concerns ownership at the divine level. Removing that
personal requirement leaves the previous model. Allowing divine
personality instead leaves all the other attributions unchanged. -/
theorem personal_bridge :
    (∀ m, Claims m → ¬ m.personal divine → ¬ PersonalLover m) ∧
    (∃ m, Claims m ∧ ¬ m.personal divine ∧ PersonalExpression m ∧ ¬ Upward m) ∧
    (∃ m, Claims m ∧ m.personal divine ∧ PersonalLover m) := by
  refine ⟨?_, ⟨reading false, participation.1, participation.2.2.2.1,
    participation.2.2.1, participation.2.2.2.2.1⟩,
    ⟨reading true, claims_reading true, Or.inr rfl, fun _ _ => Or.inr rfl⟩⟩
  intro m h impersonal strong
  apply impersonal
  rw [← h.wholeOwner]
  exact strong whole h.wholeLove

/-- Keep a real case of intellectual love while withdrawing Vp35.
This control sacrifices a commitment of Spinoza. -/
theorem finite_love_only :
    let m := { reading false with intellectual := fun a => a = expression }
    m.owner whole = divine ∧ m.owner expression = finite ∧
    m.part expression whole ∧ m.personal finite ∧
    (∀ a, m.passive a → m.owner a ≠ divine) ∧
    m.intellectual expression ∧ ¬ m.intellectual whole ∧
    ¬ m.personal divine ∧ PersonalLover m := by
  intro m
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, Or.inl rfl, (claims_reading false).noDivinePassion,
    rfl, by simp [m], by simp [m, reading], ?_⟩
  intro a ha
  change a = expression at ha
  subst a
  exact Or.inl rfl

end Philosophy.Critiques.Bulgakov.Spinoza
