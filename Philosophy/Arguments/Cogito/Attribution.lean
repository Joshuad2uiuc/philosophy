module

public import Philosophy.Arguments.Cogito.Instruction

@[expose] public section
namespace Philosophy.Arguments.Cogito

/- Replies to Hobbes, objection II. Who is the substantial bearer?
   An attribution nominates a candidate. The existence constraint, the
   substantial bearer condition and the typing of substance vary separately. -/
namespace Attribution
open Cartesian Instruction
variable {s : Sorts}

def used (m : Scene s) (d : Domain s) :=
  ∀ w t e, Mental (m.mode w t e) → ∃ x, m.agent w t e x ∧ d w t x

def nominates (m : Scene s) :=
  ∀ w t e, Mental (m.mode w t e) → ∃ x, m.agent w t e x

def exclusive (m : Scene s) :=
  ∀ w t e, Mental (m.mode w t e) → ∀ x y, m.agent w t e x → m.agent w t e y → x = y

def singles (m : Scene s) (p : Point s) :=
  Mine m Mental p ∧ ∀ y, m.agent p.world p.time p.token y → y = p.center

theorem available {m : Scene s} {d : Domain s} (h : used m d) :
    requires (singles m) d := by
  rintro ⟨w,t,e,x⟩ ⟨⟨live,_⟩,single⟩
  obtain ⟨y,attr,mem⟩ := h w t e live
  rw [single y attr] at mem
  exact mem

/-- Suppose every thought has candidates. If every selection of a
    substantive subject for each thought secures the first-person bridge,
    each thinking person has some uniquely attributed act here and now.
    Conversely, such an act suffices even if other attributions overlap. -/
theorem at_occasion (m : Scene s) (has : nominates m) :
    (∀ d, used m d → Grounded m Mental d) ↔ lesson m (singles m) := by
  classical
  refine ⟨?_, fun h d ok => h d (available ok)⟩
  intro h
  apply (teaches _ _).mpr
  intro p mine
  apply Classical.byContradiction
  intro missing
  let avoid : Domain s := fun w t x => ¬ (w = p.world ∧ t = p.time ∧ x = p.center)
  have many : used m avoid := by
    intro w t e live
    apply Classical.byContradiction
    intro impossible
    have all : ∀ x, m.agent w t e x → w = p.world ∧ t = p.time ∧ x = p.center :=
      fun x a => Classical.byContradiction fun hn => impossible ⟨x,a,hn⟩
    obtain ⟨x,a⟩ := has w t e live
    obtain ⟨rfl,rfl,rfl⟩ := all x a
    exact missing ⟨e,⟨live,a⟩,fun y b => (all y b).2.2⟩
  exact token_existence (h avoid many) mine ⟨rfl,rfl,rfl⟩

/-- Strengthening the test by withdrawing arbitrary other tokens restores
    exclusivity as an exact requirement, via the preceding investigation. -/
theorem isolate (m : Scene s) :
    (∀ keep d, requires (restrict (singles m) keep) d ↔
      requires (restrict (Mine m Mental) keep) d) ↔ exclusive m := by
  rw [exact_scope]
  constructor
  · intro h w t e live x y ax ay
    exact ((h ⟨w,t,e,y⟩).mpr ⟨live,ay⟩).2 x ax
  · intro h p
    exact ⟨And.left,fun a => ⟨a,fun y b => h _ _ _ a.1 y _ b a.2⟩⟩

/-- One shared candidate pool and two token-specific anchors. Each
    candidate has an anchor, even though the first token is ambiguous. -/
abbrev Demo : Sorts := ⟨Unit,Unit,Option Bool,Bool⟩
def shared : Scene Demo where
  mode := fun _ _ _ => .feel
  agent := fun _ _ e x => e = none ∨ e = some x
  bodily := fun _ _ _ => False

theorem joint :
    nominates shared ∧ (∀ d, used shared d → Grounded shared Mental d) ∧
      ¬ exclusive shared := by
  have hn : nominates shared := by
    rintro _ _ (_|x) _
    · exact ⟨true,.inl rfl⟩
    · exact ⟨x,.inr rfl⟩
  refine ⟨hn, (at_occasion shared hn).mpr ((teaches _ _).mpr ?_), ?_⟩
  · intro p _
    refine ⟨some p.center, ⟨.inr rfl,.inr rfl⟩, ?_⟩
    rintro y (e|e)
    · cases e
    · exact (Option.some.inj e).symm
  · exact fun h => Bool.noConfusion
      (h () () none (.inr rfl) false true (.inl rfl) (.inl rfl))
end Attribution

namespace Attribution
open Cartesian Instruction

structure Account where
  sorts : Sorts
  scene : Scene sorts
  real : Domain sorts
  substance : Domain sorts
  matter : Domain sorts

abbrev Claim := Account → Prop
def bearer (c : Account) : Domain c.sorts :=
  fun w t x => c.real w t x ∧ c.substance w t x

def first : Claim := fun c => Grounded c.scene Mental c.real
def someOwner : Claim := fun c => used c.scene (bearer c)
def me : Claim := fun c => Grounded c.scene Mental (bearer c)
def typed (k : Prop → Prop) : Claim := fun c =>
  Grounded c.scene Mental (fun w t x => k (c.matter w t x))
def precise : Claim := fun c => exclusive c.scene
def bystander : Claim := fun c => ∀ w t e, Mental (c.scene.mode w t e) →
    ∀ x, c.real w t x

def uniqueRoute : Claim := fun c => someOwner c ∧ precise c
def attributed : Claim := fun c => nominates c.scene ∧ me c
def physical : Claim := fun c => attributed c ∧
  ∀ w t x, Thinks c.scene w t x → bearer c w t x → c.matter w t x
def spiritual : Claim := fun c => attributed c ∧
  ∀ w t x, Thinks c.scene w t x → bearer c w t x → ¬ c.matter w t x

def yields (h q : Claim) := ∀ c, h c → q c
def panel (h : Claim) (a b d e f g i : Prop) :=
  (∃ c, h c ∧ ∃ p, Mine c.scene Mental p) ∧
  (yields h first ↔ a) ∧ (yields h someOwner ↔ b) ∧ (yields h me ↔ d) ∧
  (yields h (typed id) ↔ e) ∧ (yields h (typed Not) ↔ f) ∧
  (yields h precise ↔ g) ∧ (yields h bystander ↔ i)

theorem by_attribution : yields attributed first :=
  fun _ h w t e x live a => (h.2 w t e x live a).1

theorem by_anonymity : yields attributed someOwner := by
  intro c h w t e act
  obtain ⟨x,a⟩ := h.1 w t e act
  exact ⟨x,a,h.2 w t e x act a⟩

theorem by_uniqueness : yields uniqueRoute attributed := by
  intro c h
  have n : nominates c.scene := by
    intro w t e l
    obtain ⟨x,a,_⟩ := h.1 w t e l
    exact ⟨x,a⟩
  refine ⟨n, (at_occasion _ n).mpr ?_ _ h.1⟩
  exact (teaches _ _).mpr fun p hp =>
    ⟨p.token,hp,fun y a => h.2 _ _ _ hp.1 y _ a hp.2⟩

/- Controls with the same act, a real thinker and a bystander. Vary
   physical nature without varying the data of mental performance. -/
abbrev T : Sorts := ⟨Unit,Unit,Unit,Bool⟩
def basic (a pop sub mat : Bool → Prop) : Account where
  sorts := T
  scene := ⟨fun _ _ _ => .conceive,fun _ _ _ x => a x,fun _ _ _ => False⟩
  real := fun _ _ x => pop x
  substance := fun _ _ x => sub x
  matter := fun _ _ x => mat x

def pick (x : Bool) := x = true
def anyone (_ : Bool) := True
def noOne (_ : Bool) := False
def test (k : Prop) := basic pick pick pick (fun _ => k)

theorem joint_control (k : Prop) :
    uniqueRoute (test k) ∧ attributed (test k) ∧
    (∃ p, Mine (test k).scene Mental p) ∧ ¬bystander (test k) ∧
    (typed id (test k) ↔ k) ∧ (typed Not (test k) ↔ ¬k) := by
  have u : uniqueRoute (test k) :=
    ⟨fun _ _ _ _ => ⟨true,rfl,rfl,rfl⟩,fun _ _ _ _ _ _ a b =>
        Eq.trans (show _ = true from a) (Eq.symm b)⟩
  have l : Mental .conceive := .inl (.inl rfl)
  exact ⟨u,by_uniqueness _ u,⟨⟨(),(),(),true⟩,l,rfl⟩,
    fun h => Bool.noConfusion (show false = true from h () () () l false),
    ⟨fun h => h () () () true l rfl,fun v _ _ _ _ _ _ => v⟩,
    ⟨fun h => h () () () true l rfl,fun v _ _ _ _ _ _ => v⟩⟩

theorem ambiguity (k : Prop) :
    let b := basic anyone anyone anyone (fun _ => k)
    attributed b ∧ ¬precise b ∧ (∀ w t x, b.matter w t x ↔ k) :=
  ⟨⟨fun _ _ _ _ => ⟨true,True.intro⟩,fun _ _ _ _ _ _ => ⟨True.intro,True.intro⟩⟩,
    fun h => Bool.noConfusion
      (h () () () (.inl (.inl rfl)) false true True.intro True.intro),
    fun _ _ _ => Iff.rfl⟩

theorem crossed :
    let b := basic anyone pick pick anyone
    someOwner b ∧ ¬first b ∧ ¬me b :=
  ⟨fun _ _ _ _ => ⟨true,True.intro,rfl,rfl⟩,
   fun h => Bool.noConfusion
     (show false = true from h () () () false (.inl (.inl rfl)) True.intro),
   fun h => Bool.noConfusion
     (show false = true from (h () () () false (.inl (.inl rfl)) True.intro).1)⟩

theorem unbound :
    first (basic noOne noOne noOne noOne) ∧
    ¬someOwner (basic noOne noOne noOne noOne) ∧
    first (basic pick pick noOne anyone) ∧ ¬me (basic pick pick noOne anyone) := by
  refine ⟨fun _ _ _ _ _ h => h,?_,fun _ _ _ _ _ h => h,
    fun h => (h () () () true (.inl (.inl rfl)) rfl).2⟩
  intro h
  obtain ⟨_,x,_⟩ := h () () () (.inl (.inl rfl))
  exact x
end Attribution

namespace Attribution
open Cartesian

theorem on_actual (q : Claim) (k : Prop) (hq : q (test k)) :
    (∃ c, q c ∧ ∃ p, Mine c.scene Mental p) ∧ ¬ yields q bystander :=
  ⟨⟨test k,hq,(joint_control k).2.2.1⟩,fun h => (joint_control k).2.2.2.1 (h _ hq)⟩

theorem unresolved (q : Claim) (hq : yields uniqueRoute q) :
    ¬ yields q (typed id) ∧ ¬ yields q (typed Not) :=
  ⟨fun h => (joint_control False).2.2.2.2.1.mp (h _ (hq _ (joint_control False).1)),
   fun h => (joint_control True).2.2.2.2.2.mp (h _ (hq _ (joint_control True).1)) True.intro⟩

theorem direct_only : panel first True False False False False False False := by
  have z := on_actual first True (by_attribution _ (joint_control True).2.1)
  have k := unresolved first (fun _ h => by_attribution _ (by_uniqueness _ h))
  simp only [panel, iff_true, iff_false]
  exact ⟨z.1,fun _ h => h,fun h => unbound.2.1 (h _ unbound.1),
    fun h => unbound.2.2.2 (h _ unbound.2.2.1),k.1,k.2,
    fun h => (ambiguity False).2.1 (h _ (by_attribution _ (ambiguity False).1)),z.2⟩

theorem existential_only : panel someOwner False True False False False False False := by
  have z := on_actual someOwner True (joint_control True).1.1
  have k := unresolved someOwner (fun _ h => h.1)
  simp only [panel, iff_true, iff_false]
  exact ⟨z.1,fun h => crossed.2.1 (h _ crossed.1),fun _ h => h,
    fun h => crossed.2.2 (h _ crossed.1),k.1,k.2,
    fun h => (ambiguity False).2.1 (h _ (by_anonymity _ (ambiguity False).1)),z.2⟩

theorem named : panel attributed True True True False False False False := by
  have z := on_actual attributed True (joint_control True).2.1
  have k := unresolved attributed by_uniqueness
  simp only [panel, iff_true, iff_false]
  exact ⟨z.1,by_attribution,by_anonymity,fun _ h => h.2,k.1,k.2,
    fun h => (ambiguity False).2.1 (h _ (ambiguity False).1),z.2⟩

theorem single : panel uniqueRoute True True True False False True False := by
  have z := on_actual uniqueRoute True (joint_control True).1
  have k := unresolved uniqueRoute (fun _ h => h)
  simp only [panel, iff_true, iff_false]
  exact ⟨z.1,fun _ h => by_attribution _ (by_uniqueness _ h),fun _ h => h.1,
    fun _ h => (by_uniqueness _ h).2,k.1,k.2,fun _ h => h.2,z.2⟩

theorem material : panel physical True True True True False False False := by
  have t : physical (test True) := ⟨(joint_control True).2.1,fun _ _ _ _ _ => True.intro⟩
  have z := on_actual physical True t
  simp only [panel, iff_true, iff_false]
  exact ⟨z.1,fun _ h => by_attribution _ h.1,fun _ h => by_anonymity _ h.1,
    fun _ h => h.1.2, fun _ h w s e x a b => h.2 w s x ⟨e,a,b⟩ (h.1.2 w s e x a b),
    fun h => (joint_control True).2.2.2.2.2.mp (h _ t) True.intro,
    fun h => (ambiguity True).2.1 (h _ ⟨(ambiguity True).1,fun _ _ _ _ _ => True.intro⟩),z.2⟩

theorem immaterial : panel spiritual True True True False True False False := by
  have t : spiritual (test False) := ⟨(joint_control False).2.1,fun _ _ _ _ _ h => h⟩
  have z := on_actual spiritual False t
  simp only [panel, iff_true, iff_false]
  exact ⟨z.1,fun _ h => by_attribution _ h.1,fun _ h => by_anonymity _ h.1,
    fun _ h => h.1.2, fun h => (joint_control False).2.2.2.2.1.mp (h _ t),
    fun _ h w s e x a b => h.2 w s x ⟨e,a,b⟩ (h.1.2 w s e x a b),
    fun h => (ambiguity False).2.1 (h _ ⟨(ambiguity False).1,fun _ _ _ _ _ p => p⟩),z.2⟩
end Attribution

end Philosophy.Arguments.Cogito
