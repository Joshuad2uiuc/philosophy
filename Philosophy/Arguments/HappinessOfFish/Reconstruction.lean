module

public import Std

/-!
# Zhuangzi and Huizi — The happiness of fish

Can Huizi know that Zhuangzi lacks knowledge of the fish’s joy while conceding that he does not
know Zhuangzi?
-/

@[expose] public section
namespace Philosophy.Arguments.HappinessOfFish

/-!
The last exchange of Zhuangzi 17. A signal records the discriminations
available to an observer. Assertions, questions and their propriety are
kept distinct from truth. No species boundary is built into knowledge.
-/
namespace Reconstruction
variable {W H Z S : Type}

def K (obs : W → H) (p : W → Prop) (w : W) :=
  ∀ v, obs v = obs w → p v

def ignorant (obs : W → H) (p : W → Prop) (w : W) := ¬ K obs p w

theorem factive (obs : W → H) (p : W → Prop) (w : W) (k : K obs p w) : p w :=
  k w rfl

theorem open_possibility (obs : W → H) (p : W → Prop) (w : W) :
    ignorant obs p w ↔ ∃ v, obs v = obs w ∧ ¬ p v := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro impossible
    apply no
    intro v hv
    exact Classical.byContradiction fun nh => impossible ⟨v, hv, nh⟩
  · rintro ⟨v, eq, no⟩ k
    exact no (k v eq)

/-- Huizi can know a particular failure of knowledge when every scene
open to him leaves Zhuangzi at least one contrary possibility. -/
theorem knows_ignorance_iff (h : W → H) (z : W → Z) (p : W → Prop) (w : W) :
    K h (ignorant z p) w ↔
      ∀ v, h v = h w → ∃ u, z u = z v ∧ ¬ p u :=
  ⟨fun k v hv => (open_possibility z p v).mp (k v hv),
   fun test v hv => (open_possibility z p v).mpr (test v hv)⟩

/-- A stronger reading asks whether the observer can settle the question
either way. Failing to know that p can include knowing that p is false. -/
def unsettled (z : W → Z) (p : W → Prop) (w : W) :=
  ignorant z p w ∧ ignorant z (fun v => ¬ p v) w

theorem knows_unsettled_iff (h : W → H) (z : W → Z) (p : W → Prop) (w : W) :
    K h (unsettled z p) w ↔
      ∀ v, h v = h w →
        (∃ u, z u = z v ∧ ¬ p u) ∧ (∃ u, z u = z v ∧ p u) := by
  constructor
  · intro k v hv
    obtain ⟨no, yes⟩ := k v hv
    obtain ⟨u, same, nn⟩ := (open_possibility _ _ _).mp yes
    exact ⟨(open_possibility _ _ _).mp no, u, same, Classical.byContradiction nn⟩
  · intro test v hv
    obtain ⟨no, u, same, yes⟩ := test v hv
    exact ⟨(open_possibility _ _ _).mpr no, fun k => k u same yes⟩

theorem known_joy (h : W → H) (z : W → Z) (p : W → Prop) (w : W)
    (joy : K h p w) :
    K h (unsettled z p) w ↔ K h (ignorant z p) w := by
  rw [knows_unsettled_iff, knows_ignorance_iff]
  exact ⟨fun k v hv => (k v hv).1, fun k v hv => ⟨k v hv, v, rfl, joy v hv⟩⟩

/-- Not knowing that someone is ignorant is compatible with ignorance.
It takes only one scene in which the other person's evidence suffices. -/
theorem rejoinder_iff (h : W → H) (z : W → Z) (p : W → Prop) (w : W) :
    ¬ K h (ignorant z p) w ↔ ∃ v, h v = h w ∧ K z p v := by
  constructor
  · intro no
    obtain ⟨v, hv, maybe⟩ := (open_possibility h (ignorant z p) w).mp no
    exact ⟨v, hv, Classical.byContradiction maybe⟩
  · rintro ⟨v, hv, knows⟩ k
    exact k v hv knows

/-- A strong gloss on knowing the other: settle every question of
what that person knows. -/
def readsAll (h : W → H) (z : W → Z) (w : W) :=
  ∀ p, K h (K z p) w ∨ K h (ignorant z p) w

def refinesAt (h : W → H) (z : W → Z) (w : W) :=
  ∀ v, h v = h w → z v = z w

theorem reads_all_iff (h : W → H) (z : W → Z) (w : W) :
    readsAll h z w ↔ refinesAt h z w := by
  constructor
  · intro read v hv
    let p := fun u => z u = z w
    have kz : K z p w := fun _ eq => eq
    rcases read p with yes | no
    · exact factive z p v (yes v hv)
    · exact False.elim (no w rfl kz)
  · intro fine p
    by_cases yes : K z p w
    · exact .inl fun v hv u hu => yes u (hu.trans (fine v hv))
    · exact .inr fun v hv k => yes fun u hu => k u (hu.trans (fine v hv).symm)

/-- Sharing a view of the fish suffices for every positive attribution
of knowledge just when the questioner can discriminate the other view. -/
theorem projection_iff (h : W → H) (z : W → Z) (w : W) :
    (∀ p, K z p w → K h (K z p) w) ↔ refinesAt h z w := by
  constructor
  · intro passes v hv
    have p : K z (fun u => z u = z w) w := fun _ eq => eq
    exact passes _ p v hv v rfl
  · exact fun fine _ knows v hv u hu => knows u (hu.trans (fine v hv))

/-- A global species restriction, if true throughout the space of
possibilities, is itself enough to support the sceptic's particular claim. -/
theorem uniform_barrier (z : W → Z) (p : W → Prop) (blocked : ∀ w, ignorant z p w)
    (h : W → H) (w : W) : K h (ignorant z p) w :=
  fun v _ => blocked v

/-- Under a shared standard of warranted assertion the unrestricted
ban on knowing any fact about another mind defeats a confident denial. -/
def entitled (obs : W → H) (claim : W → Prop) (w : W) := K obs claim w

theorem assertion_cost (h : W → H) (z : W → Z) (p : W → Prop) (w : W)
    (privateFacts : (W → Prop) → Prop) (counts : privateFacts (ignorant z p))
    (barrier : ∀ q, privateFacts q → ¬ K h q w) :
    ¬ entitled h (ignorant z p) w :=
  barrier _ counts

/-- On the source-request reading, Huizi asks only where Zhuangzi
knows from. The force of the question must itself be warranted. -/
def sourceRule (asked : W → Prop) (z : W → Z) (p : W → Prop) (v : W) :=
  asked v → K z p v

theorem request_iff (h : W → H) (z : W → Z) (p asked : W → Prop) (w : W)
    (heard : K h asked w) :
    K h (sourceRule asked z p) w ↔ K h (K z p) w :=
  ⟨fun rule v hv => rule v hv (heard v hv), fun k v hv _ => k v hv⟩

/-- Adding a site description to an observer's evidence. -/
def withSite (h : W → H) (site : W → S) (w : W) := (h w, site w)

/-- A report changes a negative answer to a positive one exactly
when there was a counterexample and every counterexample is excluded. -/
theorem update_iff (h : W → H) (site : W → S) (p : W → Prop) (w : W) :
    (ignorant h p w ∧ K (withSite h site) p w) ↔
      (∃ v, h v = h w ∧ ¬ p v) ∧
      ∀ v, h v = h w → ¬ p v → site v ≠ site w := by
  rw [open_possibility]
  constructor
  · rintro ⟨before, after⟩
    exact ⟨before, fun v hv no same => no (after v (Prod.ext hv same))⟩
  · rintro ⟨before, rulesOut⟩
    refine ⟨before, ?_⟩
    intro v hv
    exact Classical.byContradiction fun no =>
      rulesOut v (congrArg Prod.fst hv) no (congrArg Prod.snd hv)

theorem shared_site (h : W → H) (site : W → S) (p : W → Prop) (w : W)
    (known : refinesAt h site w) : K (withSite h site) p w ↔ K h p w :=
  ⟨fun k v hv => k v (Prod.ext hv (known v hv)), fun k v hv => k v (congrArg Prod.fst hv)⟩

/-! Eight scenes. An easy-looking display can be misleading in a current.
Zhuangzi can discern the current in this illustration. Huizi sees only the
display. Both share the location. The link to affect is the disputed part. -/

structure Scene where
  easy : Bool
  calm : Bool
  enjoys : Bool

def hView (s : Scene) := s.easy
def zView (s : Scene) := (s.easy, s.calm)
def here (_ : Scene) := ()
def askedHere (s : Scene) := s.easy = true
def hidden (s : Scene) := s.enjoys = true
def publicJoy (s : Scene) := s.easy = true ∧ (s.calm = true ∨ hidden s)

def still : Scene := ⟨true, true, true⟩
def swift : Scene := ⟨true, false, true⟩
def struggling : Scene := ⟨true, false, false⟩

theorem signal_test (w : Scene) : K zView publicJoy w ↔ w.easy = true ∧ w.calm = true := by
  constructor
  · intro k
    have exactTest := k ⟨w.easy, w.calm, false⟩ rfl
    exact ⟨exactTest.1, exactTest.2.resolve_right Bool.noConfusion⟩
  · rintro ⟨easy, calm⟩ v hv
    exact ⟨(congrArg Prod.fst hv).trans easy, .inl ((congrArg Prod.snd hv).trans calm)⟩

theorem shared_bridge :
    K zView publicJoy still ∧ ¬ K hView publicJoy still ∧
    K (withSite hView Scene.calm) publicJoy still ∧
    ¬ K (withSite hView here) publicJoy still ∧
    K zView (K zView publicJoy) still := by
  have direct := (signal_test still).mpr ⟨rfl, rfl⟩
  have limited : ¬ K hView publicJoy still :=
    fun k => (k struggling rfl).2.elim Bool.noConfusion Bool.noConfusion
  exact ⟨direct, limited, direct,
    fun k => limited ((shared_site _ _ _ _ (fun _ _ => rfl)).mp k),
    fun _ eq _ eq' => direct _ (eq'.trans eq)⟩

theorem challenge_is_open :
    publicJoy swift ∧ ignorant zView publicJoy swift ∧
    ¬ K hView (ignorant zView publicJoy) swift ∧
    ¬ K hView (K zView publicJoy) swift ∧ K hView askedHere swift ∧
    ¬ K hView (sourceRule askedHere zView publicJoy) swift := by
  have no : ignorant zView publicJoy swift := fun k =>
    Bool.noConfusion ((signal_test _).mp k).2
  have heard : K hView askedHere swift := fun _ eq => eq
  have uncertain : ¬ K hView (K zView publicJoy) swift := fun h => no (h _ rfl)
  exact ⟨⟨rfl, .inr rfl⟩, no, (rejoinder_iff _ _ _ _).mpr ⟨still, rfl, shared_bridge.1⟩,
    uncertain, heard, fun h => uncertain ((request_iff _ _ _ _ _ heard).mp h)⟩

theorem specific_without_total :
    ¬ readsAll hView zView still ∧ K hView (ignorant zView hidden) still ∧
    hidden still ∧ K zView publicJoy still := by
  have block (w : Scene) : ignorant zView hidden w :=
    fun k => Bool.noConfusion (k ⟨w.easy, w.calm, false⟩ rfl)
  refine ⟨?_, uniform_barrier _ _ block _ _, rfl, shared_bridge.1⟩
  intro read
  have bad := (reads_all_iff _ _ _).mp read swift rfl
  exact Bool.noConfusion (congrArg Prod.snd bad)

theorem hidden_unsettled (w : Scene) : K hView (unsettled zView hidden) w := by
  rw [knows_unsettled_iff]
  exact fun v _ => ⟨⟨⟨v.easy, v.calm, false⟩, rfl, Bool.noConfusion⟩,
    ⟨v.easy, v.calm, true⟩, rfl, rfl⟩

/-- Three scenes. The shared view tells H nothing. Z can recognize
distress, but an easy display can be genuine or misleading. -/
def display (s : Option Bool) := s.isSome
def happy (s : Option Bool) := s = some true
def far (_ : Option Bool) := ()

theorem ignorance_gap :
    happy (some true) ∧ unsettled display happy (some true) ∧
    K far (ignorant display happy) (some true) ∧
    ¬ K far (unsettled display happy) (some true) := by
  have no (v) : ignorant display happy v := by
    rw [open_possibility]
    cases v with
    | none => exact ⟨none, rfl, by simp [happy]⟩
    | some _ => exact ⟨some false, rfl, by simp [happy]⟩
  have distressed : K display (fun u => ¬ happy u) none := by
    rintro u hu rfl
    cases hu
  exact ⟨rfl, ⟨no _, fun k => k (some true) rfl rfl⟩,
    fun v _ => no v, fun k => (k none rfl).2 distressed⟩

end Reconstruction

end Philosophy.Arguments.HappinessOfFish
end
