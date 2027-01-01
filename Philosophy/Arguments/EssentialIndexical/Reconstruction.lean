module

public import Std

/-!
# Perry — The essential indexical

Must the shopper be sure the sugar is spilling from his own cart before it makes sense to
inspect it?
-/

@[expose] public section
namespace Philosophy.Arguments.EssentialIndexical

/-! An action test for an informational reading of Perry's shopper.
    An alternative records both a world and a candidate location of the
    subject in that world. An act may operate on something other than
    the agent's own cart. -/
namespace Reconstruction

abbrev State (W C : Type) := W → C → Prop
variable {W C O : Type} {e f : State W C}

def Live (e : State W C) := ∃ w c, e w c
def Holds (e p : State W C) := ∀ w c, e w c → p w c
def About (e : State W C) (p : W → Prop) := Holds e (fun w _ => p w)
def Worlds (e : State W C) (w : W) := ∃ c, e w c

theorem object_profile (e f : State W C) :
    (∀ p, About e p ↔ About f p) ↔ ∀ w, Worlds e w ↔ Worlds f w := by
  constructor
  · intro h w
    constructor
    · rintro ⟨c,hc⟩
      exact (h (Worlds f)).mpr (fun _ a ha => ⟨a, ha⟩) w c hc
    · rintro ⟨c,hc⟩
      exact (h (Worlds e)).mp (fun _ a ha => ⟨a, ha⟩) w c hc
  · intro h p
    constructor
    · intro b w c hw
      obtain ⟨a,ha⟩ := (h w).mpr ⟨c,hw⟩
      exact b w a ha
    · intro b w c hw
      obtain ⟨a,ha⟩ := (h w).mp ⟨c,hw⟩
      exact b w a ha

def update (e p : State W C) : State W C := fun w c => e w c ∧ p w c

theorem unchanged (e p : State W C) :
    (∀ q, About e q ↔ About (update e p) q) ↔
    ∀ w, Worlds e w → ∃ c, e w c ∧ p w c := by
  rw [object_profile]
  exact ⟨fun h w => (h w).mp, fun h w => ⟨h w,fun ⟨a,k⟩ => ⟨a,k.1⟩⟩⟩

/-! An explicit practical bridge. A smaller worst-case loss is preferred.
    The fixed trail cost idealizes a reliable, slower investigation. -/

structure Costs where
  inspect : Nat
  follow : Nat
  missed : Nat

def Window (k : Costs) := k.inspect < k.follow ∧ k.follow < k.inspect + k.missed

inductive Act where
  | inspect | follow

def Bound (k : Costs) (works e : State W C) : Act → Nat → Prop
  | .inspect, b => ∀ w c, e w c →
      (works w c → k.inspect ≤ b) ∧ (¬works w c → k.inspect + k.missed ≤ b)
  | .follow, b => ∀ w c, e w c → k.follow ≤ b

def Prefer (k : Costs) (works e : State W C) (a b : Act) : Prop :=
  ∃ t, Bound k works e a t ∧ ¬ Bound k works e b t

variable {k : Costs} {works : State W C}

theorem exclusive {a b : Act} (h : Prefer k works e a b) :
    ¬ Prefer k works e b a := by
  rintro ⟨s,bs,na⟩
  obtain ⟨t,at',nb⟩ := h
  have mono : ∀ a r t, Bound k works e a r → r ≤ t → Bound k works e a t := by
    intro a r t br le
    cases a with
    | inspect =>
      exact fun w c h => ⟨fun p => Nat.le_trans ((br w c h).1 p) le,
        fun p => Nat.le_trans ((br w c h).2 p) le⟩
    | follow => exact fun w c h => Nat.le_trans (br w c h) le
  rcases Nat.le_total s t with st | ts
  · exact nb (mono b _ _ bs st)
  · exact na (mono a _ _ at' ts)

theorem inspect_iff (win : Window k) (live : Live e) :
    Prefer k works e .inspect .follow ↔ Holds e works := by
  obtain ⟨w,c,hw⟩ := live
  obtain ⟨cheap,costly⟩ := win
  constructor
  · rintro ⟨b,ok,tooSlow⟩ u a ha
    apply Classical.byContradiction
    intro miss
    exact tooSlow (fun _ _ _ => Nat.le_trans (Nat.le_of_lt costly) ((ok u a ha).2 miss))
  · intro h
    exact ⟨k.inspect, fun u a e' => ⟨fun _ => Nat.le_refl _,fun n => (n (h u a e')).elim⟩,
      fun b => Nat.not_le.mpr cheap (b w c hw)⟩

theorem follow_iff (win : Window k) (live : Live e) :
    Prefer k works e .follow .inspect ↔ ¬ Holds e works := by
  constructor
  · exact fun h ok => exclusive h ((inspect_iff win live).mpr ok)
  · intro fail
    refine ⟨k.follow, fun _ _ _ => Nat.le_refl _, ?_⟩
    intro bound
    apply fail
    intro w c h
    exact Classical.byContradiction (fun bad => Nat.not_le.mpr win.2 ((bound w c h).2 bad))

/-- An update can reverse the action while preserving every world proposition
    exactly if it retains a center per world, removes all failures and the
    initial information includes a possible failure. -/
theorem reversal (win : Window k) (live : Live e) (cue : State W C) :
    ((∀ q, About e q ↔ About (update e cue) q) ∧
      Prefer k works e .follow .inspect ∧
      Prefer k works (update e cue) .inspect .follow) ↔
    (∀ w, Worlds e w → ∃ c, e w c ∧ cue w c) ∧
      ¬ Holds e works ∧ Holds (update e cue) works := by
  rw [unchanged, follow_iff win live]
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨w,d,hd⟩ := live
    exact ⟨a, b, (inspect_iff win ⟨w,a w ⟨d,hd⟩⟩).mp c⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨w,d,hd⟩ := live
    exact ⟨a, b, (inspect_iff win ⟨w,a w ⟨d,hd⟩⟩).mpr c⟩

/-! Can a representation enriched with an observation predict the action?
    Two states must even share an actual pointed world in the test below. -/

def Profile (tag : W → C → O) (e : State W C) (q : W → O → Prop) : Prop :=
  ∀ w c, e w c → q w (tag w c)

def Sufficient (k : Costs) (works allowed : State W C) (tag : W → C → O) : Prop :=
  ∀ e f, Holds e allowed → Holds f allowed →
    (∃ w c, e w c ∧ f w c) →
    (∀ q, Profile tag e q ↔ Profile tag f q) →
    (Prefer k works e .inspect .follow ↔ Prefer k works f .inspect .follow)

def Resolves (works allowed : State W C) (tag : W → C → O) : Prop :=
  ∀ w c d, allowed w c → allowed w d → tag w c = tag w d → works w c → works w d

/-- If tags resolve efficacy, one question on worlds and tags suffices. -/
theorem encode {tag : W → C → O} (r : Resolves works e tag) :
    ∃ p : W → O → Prop, ∀ w c, e w c → (works w c ↔ p w (tag w c)) := by
  refine ⟨fun w i => ∃ c, e w c ∧ tag w c = i ∧ works w c, ?_⟩
  exact fun w c h => ⟨fun ok => ⟨c,h,rfl,ok⟩,
    fun ⟨d,hd,t,k⟩ => r w d c hd h t k⟩

theorem sufficiency (win : Window k) (allowed works : State W C) (tag : W → C → O) :
    Sufficient k works allowed tag ↔ Resolves works allowed tag := by
  constructor
  · intro enough w c d hc hd same yes
    let i : State W C := fun u a => u = w ∧ a = c
    let j : State W C := fun u a => u = w ∧ (a = c ∨ a = d)
    have hi : Holds i allowed := by
      rintro _ _ ⟨rfl,rfl⟩
      exact hc
    have hj : Holds j allowed := by
      rintro _ _ ⟨rfl,h⟩
      rcases h with rfl|rfl
      · exact hc
      · exact hd
    have eq : ∀ q, Profile tag i q ↔ Profile tag j q := by
      intro q
      constructor
      · rintro h _ _ ⟨rfl,h'⟩
        rcases h' with rfl|rfl
        · exact h _ _ ⟨rfl,rfl⟩
        · rw [← same]
          exact h _ _ ⟨rfl,rfl⟩
      · exact fun h u a ha => h u a ⟨ha.1,.inl ha.2⟩
    have eq' := enough i j hi hj ⟨w,c,⟨rfl,rfl⟩,rfl,.inl rfl⟩ eq
    rw [inspect_iff win ⟨w,c,rfl,rfl⟩, inspect_iff win ⟨w,c,rfl,.inl rfl⟩] at eq'
    have ok : Holds i works := by
      rintro _ _ ⟨rfl,rfl⟩
      exact yes
    exact eq'.mp ok w d ⟨rfl,.inr rfl⟩
  · intro r e f he hf share eq
    obtain ⟨w,c,ew,fw⟩ := share
    obtain ⟨p,h⟩ := encode r
    have lift : ∀ g, Holds g allowed → (Holds g works ↔ Profile tag g p) := by
      intro g hg
      exact ⟨fun z u a hv => (h u a (hg u a hv)).mp (z u a hv),
        fun z u a hv => (h u a (hg u a hv)).mpr (z u a hv)⟩
    rw [inspect_iff win ⟨w,c,ew⟩, inspect_iff win ⟨w,c,fw⟩, lift _ he, lift _ hf]
    exact eq p

/-- Direct access to the relevant cart can work without recovering
    the identity of the agent using it. -/
theorem inventory {Cart : Type} (win : Window k) (allowed : State W C)
    (spill : W → Cart) (control : W → C → Cart) :
    Sufficient k (fun w c => control w c = spill w) allowed control := by
  apply (sufficiency win ..).mpr
  exact fun _ _ _ _ _ same ok => same.symm.trans ok

/-- The very same information can rationalize inspecting without any
    self-location when delay costs more than even a failed inspection. -/
theorem impatient (cheap : k.inspect + k.missed < k.follow) (live : Live e) :
    Prefer k works e .inspect .follow := by
  obtain ⟨w,c,h⟩ := live
  exact ⟨_, fun _ _ _ => ⟨fun _ => Nat.le_add_right _ _,fun _ => Nat.le_refl _⟩,
    fun b => Nat.not_le.mpr cheap (b w c h)⟩

/-- An alternative decision rule compares expected losses. We use
    unnormalized natural weights for success and failure. -/
def ByMean (k : Costs) (good bad : Nat) : Prop :=
  good * k.inspect + bad * (k.inspect + k.missed) < (good + bad) * k.follow

theorem threshold (good bad low high cost : Nat) :
    ByMean ⟨low, low + high, cost⟩ good bad ↔
    bad * cost < (good + bad) * high := by
  simp only [ByMean, Nat.mul_add, Nat.add_mul]
  omega

namespace Store
inductive Person where | john | other
open Person
abbrev World := Person × Bool
def making (p : Person) (w : World) : Prop := w.1 = p
def mine : State World Person := fun w c => making c w
def before : State World Person := fun w _ => making john w
def after := update before mine
def k₀ : Costs := ⟨1,3,6⟩
theorem range : Window k₀ := ⟨by decide,by decide⟩
theorem before_live : Live before := ⟨(john,false),john,rfl⟩

/-- A strengthened version of Perry's contrast. Even the name is
    available earlier. Only identification with its bearer is at issue. -/
theorem shopper :
    before (john,false) john ∧ after (john,false) john ∧
    About before (making john) ∧ About after (making john) ∧
    (∀ q, About before q ↔ About after q) ∧
    Prefer k₀ mine before .follow .inspect ∧
    Prefer k₀ mine after .inspect .follow := by
  refine ⟨rfl,⟨rfl,rfl⟩,fun _ _ h => h, fun _ _ h => h.1, ?_⟩
  apply (reversal range before_live mine).mpr
  exact ⟨fun _ ⟨_,h⟩ => ⟨john,h,h⟩, fun h => Person.noConfusion
    (h (john,false) other rfl), fun _ _ h => h.2⟩

theorem name_link :
    ∀ e : State World Person, About e (making john) →
      (Holds e mine ↔ Holds e (fun _ c => c = john)) := by
  intro e know
  exact ⟨fun h w c hc => (h w c hc).symm.trans (know w c hc),
    fun h w c hc => (know w c hc).trans (h w c hc).symm⟩

theorem hidden :
    ¬ Sufficient k₀ mine (fun _ _ => True) (fun _ _ => ()) := by
  intro h
  exact Person.noConfusion ((sufficiency range ..).mp h (john,false) john other
    True.intro True.intro rfl rfl)

theorem alternate :
    ¬ Holds before mine ∧ Prefer (Costs.mk 1 9 6) mine before .inspect .follow ∧
    Prefer k₀ (fun w _ => making john w) before .inspect .follow := by
  exact ⟨fun h => Person.noConfusion (h (john,false) other rfl),
    impatient (by decide) before_live,
    (inspect_iff range before_live).mpr (fun _ _ h => h)⟩
/-- At the same fees, put positive mass on each live alternative.
    Three units of mass on each John center and one on each other center. -/
theorem risk :
    Prefer k₀ mine before .follow .inspect ∧ ByMean k₀ 6 2 ∧ ¬ ByMean k₀ 4 4 :=
  ⟨(follow_iff range before_live).mpr alternate.1, by unfold ByMean k₀; decide, by unfold ByMean k₀; decide⟩

def otherState : State World Person := fun w c => w.1 = other ∧ c = other

theorem same_role :
    Holds after mine ∧ Holds otherState mine ∧ Prefer k₀ mine otherState .inspect .follow ∧
    About after (making john) ∧ ¬ About otherState (making john) := by
  have self : Holds otherState mine := fun _ _ h => h.1.trans h.2.symm
  exact ⟨fun _ _ h => h.2, self, (inspect_iff range ⟨(other,true),other,rfl,rfl⟩).mpr self,
    fun _ _ h => h.1, fun h => Person.noConfusion (h (other,true) other ⟨rfl,rfl⟩)⟩
end Store
end Reconstruction

end Philosophy.Arguments.EssentialIndexical
end
