module

public import Philosophy.Arguments.RealDistinction.Reconstruction

/-!
# Descartes — The real distinction of mind and body

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.RealDistinction

/-!
## Alternative premises

Can a mind exist alone yet fail to realize the idea of unextended thought there?
-/

namespace Alternatives
open Reconstruction Reconstruction.Created Reconstruction.Attribute
variable {W O F : Type} (m : Creation W O F)
def alone (x : O) (d : Idea F) :=
  ∃ w, (∀ a, m.existsAt w a ↔ a = x) ∧ Fits (m.has w x) d

def persists (x : O) (d : Idea F) :=
  ∀ w u, m.existsAt u x → (∀ a, m.existsAt u a → m.existsAt w a) →
    ∀ f, d.affirms f → m.has w x f → m.has u x f

def noNew (x : O) (d : Idea F) :=
  ∀ w u, m.existsAt u x → (∀ a, m.existsAt u a → m.existsAt w a) →
    ∀ f, d.denies f → m.has u x f → m.has w x f

theorem signed {need : O → O → Prop} {x : O} {d : Idea F}
    (real : Realizes m x d) (ind : Substance need x) (can : CanRetain m need)
    (yes : persists m x d) (no : noNew m x d) : alone m x d := by
  obtain ⟨w,hx,fit⟩ := real
  obtain ⟨u,hu⟩ := can w (fun a => a = x)
    (by rintro _ b rfl h; exact ind b h)
  have ux := (hu x).mpr ⟨hx,rfl⟩
  have sub : ∀ a, m.existsAt u a → m.existsAt w a := fun a h => ((hu a).mp h).1
  refine ⟨u, fun a => ⟨fun h => ((hu a).mp h).2, ?_⟩, ?_, ?_⟩
  · rintro rfl
    exact ux
  · exact fun f h => yes w u ux sub f h (fit.1 f h)
  · exact fun f h g => fit.2 f h (no w u ux sub f h g)

def altered : Creation (Created → Prop) Created Attribute where
  existsAt w a := w a
  has w a f := nativeFeature a = f ∨ (a = mind ∧ f = extension ∧ ¬w body)

theorem counter :
    Productive altered clearProfile ∧ Essential altered mind thought ∧
    Essential altered body extension ∧ CanRetain altered Eq ∧
    Separable altered mind body ∧ persists altered mind (profile mind) ∧
    ¬alone altered mind (profile mind) := by
  refine ⟨?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun w s _ => ⟨fun a => w a ∧ s a, fun _ => Iff.rfl⟩,
    ⟨⟨fun a => a = mind,rfl, fun h => Created.noConfusion h⟩,
     ⟨fun a => a = body,rfl, fun h => Created.noConfusion h⟩⟩,
    fun _ _ _ _ _ h _ => Or.inl h, ?_⟩
  · rintro a _ rfl
    exact ⟨fun _ => True,True.intro,fun _ h => Or.inl h,
      fun _ h g => g.elim h (fun bad => bad.2.2 True.intro)⟩
  · rintro ⟨w,one,fit⟩
    exact fit.2 extension (fun h => Attribute.noConfusion h)
      (Or.inr ⟨rfl,rfl,fun h => Created.noConfusion ((one body).mp h)⟩)

theorem control (x : Created) : alone (two Eq) x (profile x) :=
  signed _ ((compatible Eq).1 x _ rfl) (fun _ h => h.symm) (plan_rules Eq _).2
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
end Alternatives

/-!
## Boundary case

Can the two opposed ideas disclose one substance with a single principal attribute?
-/

namespace Boundary
open Reconstruction Reconstruction.Attribute Reconstruction.Created
variable {W O F : Type}

def apart (m : Creation W O F) (x y z : O) :=
  ∃ w, m.existsAt w x ∧ ¬m.existsAt w y ∧ ¬m.existsAt w z

def intersect (m : Creation W O F) :=
  ∀ u v, ∃ w, ∀ x, m.existsAt w x ↔ m.existsAt u x ∧ m.existsAt v x

theorem combine (m : Creation W O F) (x y z : O) (h : intersect m) :
    apart m x y z ↔ Without m x y ∧ Without m x z := by
  constructor
  · rintro ⟨w,hx,hy,hz⟩
    exact ⟨⟨w,hx,hy⟩,⟨w,hx,hz⟩⟩
  · rintro ⟨⟨u,hx,hy⟩,⟨v,kx,hz⟩⟩
    obtain ⟨w,eq⟩ := h u v
    exact ⟨w,(eq x).mpr ⟨hx,kx⟩,fun y' => hy ((eq y).mp y').1,
      fun z' => hz ((eq z).mp z').2⟩

theorem frozen (m : Creation W O F) (need : O → O → Prop)
    (h : Respects m need) (k : CanRetain m need) : intersect m :=
  fun u v => k u _ (h v)

abbrev Subject := Option Bool
def shape : Subject → Created
  | none => mind
  | some _ => body

def dependent : Creation (Bool × Bool) Subject Attribute where
  existsAt w x := match x with
    | none => w.1 = true
    | some i => i = w.2
  has _ x a := nativeFeature (shape x) = a

theorem possible :
    Productive dependent (fun x d => d = profile (shape x)) ∧
    Essential dependent none thought ∧
    (∀ i, Essential dependent (some i) extension ∧ Separable dependent none (some i)) ∧
    ¬apart dependent none (some true) (some false) ∧ ¬intersect dependent := by
  have sep (i : Bool) : Separable dependent none (some i) :=
    ⟨⟨(true,!i),rfl,by cases i <;> simp [dependent]⟩,⟨(false,i),rfl,Bool.false_ne_true⟩⟩
  have no : ¬apart dependent none (some true) (some false) := by
    rintro ⟨⟨b,i⟩,_,h,k⟩
    cases i with
    | true => exact h rfl
    | false => exact k rfl
  refine ⟨?_,fun _ _ => rfl,fun i => ⟨fun _ _ => rfl,sep i⟩,no,
    fun h => no ((combine _ _ _ _ h).mpr ⟨(sep true).1,(sep false).1⟩)⟩
  rintro x _ rfl
  cases x with
  | none => exact ⟨(true,true),rfl,fun _ h => h,fun _ h => h⟩
  | some i => exact ⟨(true,i),rfl,fun _ h => h,fun _ h => h⟩

theorem restrict_mind (m : Creation W O F) (x : O) (need : O → O → Prop)
    (ind : Substance need x) (here : ∃ w, m.existsAt w x)
    (power : CanRetain m need) :
    ∃ w, ∀ y, m.existsAt w y ↔ x = y := by
  obtain ⟨w,hx⟩ := here
  have closed : Closed need (fun y => x = y) := by
    rintro _ b rfl h
    exact (ind b h).symm
  obtain ⟨v,h⟩ := power w _ closed
  exact ⟨v,fun y => ⟨fun e => ((h y).mp e).2,fun e => (h y).mpr ⟨e ▸ hx,e⟩⟩⟩

theorem cannot_retain (need : Subject → Subject → Prop) (ind : Substance need none) :
    ¬CanRetain dependent need := by
  intro k
  obtain ⟨w,h⟩ := restrict_mind dependent none need ind ⟨(true,true),rfl⟩ k
  exact possible.2.2.2.1 ⟨w,(h _).mpr rfl,fun e => by have q := (h _).mp e; contradiction,
    fun e => by have q := (h _).mp e; contradiction⟩

inductive Feature | basis | thinks | spatial
  deriving DecidableEq

open Feature
def content (w : Bool) : Idea Feature :=
  ⟨fun f => f = basis ∨ f = (if w then thinks else spatial),
    fun f => f = (if w then spatial else thinks)⟩

def shared : Creation Bool Unit Feature :=
  ⟨fun _ _ => True, fun w _ f => (content w).affirms f⟩
def principal (f : Feature) := f = basis
def modeOf (f g : Feature) := f ≠ basis ∧ g = basis

theorem third :
    Opposed (content true) (content false) thinks spatial ∧
    Productive shared (fun _ d => ∃ b, d = content b) ∧
    (∀ a b, principal a → principal b → a = b) ∧
    (∀ f, principal f → Essential shared () f) ∧
    (∀ b f g, (content b).affirms f → modeOf f g → (content b).affirms g) ∧
    ¬modeOf thinks spatial ∧ ¬modeOf spatial thinks ∧
    modeOf thinks basis ∧ modeOf spatial basis ∧
    ¬Essential shared () thinks ∧ ¬Essential shared () spatial := by
  refine ⟨?_,?_,fun _ _ a b => a.trans b.symm,
    fun _ h _ _ => .inl h,fun _ _ _ _ h => .inl h.2,?_,?_,?_,?_,?_,?_⟩
  · simp [Opposed,content]
  · rintro _ _ ⟨w,rfl⟩
    refine ⟨w,trivial,fun _ h => h,?_⟩
    cases w <;> simp [shared,content]
  · simp [modeOf]
  · simp [modeOf]
  · simp [modeOf]
  · simp [modeOf]
  · intro e
    have h := e false trivial
    simp [shared,content] at h
  · intro e
    have h := e true trivial
    simp [shared,content] at h

theorem promote (m : Creation W O Feature) (x y : O)
    (head : O → Feature → Prop)
    (fixed : ∀ a f, head a f → Essential m a f)
    (spatialBody : head y spatial)
    (thinking : Realizes m x (content true)) : x ≠ y :=
  excludes_identity thinking (g := spatial) rfl (fixed y spatial spatialBody)

def plainBody : Idea Feature := ⟨fun f => f = spatial,fun f => f = thinks⟩
def distinctBase : Creation (Bool → Prop) Bool Feature :=
  ⟨fun w => w, fun _ y f => if y then (content true).affirms f else f = spatial⟩
def headOf (x : Bool) (f : Feature) := f = if x then basis else spatial

theorem split_base :
    (∀ x f g, headOf x f → headOf x g → f = g) ∧
    headOf true basis ∧ headOf false spatial ∧
    (∀ x f, headOf x f → Essential distinctBase x f) ∧
    Realizes distinctBase true (content true) ∧
    Realizes distinctBase false plainBody ∧
    Opposed (content true) plainBody thinks spatial ∧
    Separable distinctBase true false := by
  refine ⟨fun _ _ _ h k => h.trans k.symm,rfl,rfl,?_,?_,?_,?_,?_⟩
  · intro x f h w _
    cases x
    · exact h
    · exact Or.inl h
  · exact ⟨fun _ => True,trivial,fun _ h => h,by simp [distinctBase,content]⟩
  · exact ⟨fun _ => True,trivial,fun _ h => h,by simp [distinctBase,plainBody]⟩
  · simp [Opposed,content,plainBody]
  · exact ⟨⟨fun a => a = true,rfl,Bool.false_ne_true⟩,
      ⟨fun a => a = false,rfl,Ne.symm Bool.false_ne_true⟩⟩

-- A comparison of two modes can reveal a common basis. The report is a
-- separate input, not inferred merely from failure to see direct dependence.
def notices (d e : Idea Feature) (visible : Feature → Prop) :=
  ∃ f, visible f ∧ d.affirms f ∧ e.affirms f

theorem detection (x y : O) (head : O → Feature → Prop)
    (d e : Idea Feature) (visible : Feature → Prop)
    (complete : ∃ f, head x f ∧ d.affirms f)
    (represented : ∀ f, head y f → e.affirms f)
    (reliable : ∀ f, head x f → head y f → visible f)
    (noneSeen : ¬notices d e visible) : x ≠ y := by
  rintro rfl
  obtain ⟨f,h,a⟩ := complete
  exact noneSeen ⟨f,reliable f h h,a,represented f h⟩

theorem comparison :
    notices (content true) (content false) (fun _ => True) ∧
    ¬notices (content true) (content false) (fun f => f ≠ basis) ∧
    ¬notices (content true) plainBody (fun _ => True) ∧
    (∀ f, principal f → (content true).affirms f ∧ (content false).affirms f) := by
  refine ⟨⟨basis,trivial,.inl rfl,.inl rfl⟩,?_,?_,fun _ h => ⟨.inl h,.inl h⟩⟩
  · rintro ⟨f,h,hx,hy⟩
    cases f <;> simp_all [content]
  · rintro ⟨f,_,hx,hy⟩
    cases f <;> simp_all [content,plainBody]

def remaining : Creation Nat (Option Nat) Attribute where
  existsAt w x := match x with
    | none => True
    | some i => w ≤ i
  has _ x a := match x with
    | none => a = thought
    | some _ => a = extension

theorem finite_only :
    intersect remaining ∧
    (∀ xs : List Nat, ∃ w, remaining.existsAt w none ∧
      ∀ i, i ∈ xs → ¬ remaining.existsAt w (some i)) ∧
    (∀ w, ∃ i, remaining.existsAt w (some i)) ∧
    ¬CanRetain remaining Eq := by
  refine ⟨?_,?_,fun w => ⟨w,Nat.le_refl w⟩,?_⟩
  · intro u v
    refine ⟨max u v,?_⟩
    intro x
    cases x <;> simp [remaining] <;> omega
  · intro xs
    refine ⟨xs.sum+1,trivial,?_⟩
    intro i h
    change ¬xs.sum+1 ≤ i
    have lo : i ≤ xs.sum := by
      induction xs with
      | nil => simp at h
      | cons x xs ih =>
        simp only [List.mem_cons] at h
        rw [List.sum_cons]
        rcases h with eq | tail
        · omega
        · have := ih tail
          omega
    omega
  · intro h
    obtain ⟨w,e⟩ := restrict_mind remaining none Eq (fun _ p => p.symm) ⟨0,trivial⟩ h
    have bad : (none : Option Nat) = some w := (e _).mp (Nat.le_refl w)
    contradiction

end Boundary

/-!
## Related arguments

If moving a body requires extension in its mover, which step of the real distinction argument
fails?
-/

namespace Exchange

open Reconstruction Created Attribute
variable {W O : Type}

-- A reconstruction of the suggested alternatives for determining motion.
def Mechanical (drive touch shaped : W → O → Prop) :=
  ∀ w x, drive w x → touch w x ∨ shaped w x

def Physical (m : Creation W O Attribute) (touch shaped : W → O → Prop) :=
  (∀ w x, touch w x → m.has w x extension) ∧
  (∀ w x, shaped w x → m.has w x extension)

theorem mover (m : Creation W O Attribute) (drive touch shaped : W → O → Prop)
    (k : Mechanical drive touch shaped) (q : Physical m touch shaped) :
    ∀ w x, drive w x → m.has w x extension := by
  intro w x h
  exact (k w x h).elim (q.1 w x) (q.2 w x)

theorem objection (m : Creation W O Attribute) (drive : W → O → Prop) (x : O)
    (ext : ∀ w a, drive w a → m.has w a extension)
    (denial : ∀ w, m.existsAt w x → ¬ m.has w x extension) :
    ¬ ∃ w, m.existsAt w x ∧ drive w x := by
  rintro ⟨w,h,a⟩
  exact denial w h (ext w x a)

-- Two created substances and an extra corporeal mover.
abbrev Agent := Option Created
abbrev World := Agent → Prop
def soul : Agent := some mind
def target : Agent := some body
def together (w : World) := w soul ∧ w target
def actual : World := fun _ => True

def setup (spatial : Bool) : Creation World Agent Attribute where
  existsAt w x := w x
  has w x f := match f with
    | thought => x = soul
    | extension => x ≠ soul ∨ (spatial = true ∧ together w)

def clear (x : Agent) (d : Idea Attribute) := ∃ a, x = some a ∧ d = profile a

theorem inputs (s : Bool) :
    Productive (setup s) clear ∧ Essential (setup s) soul thought ∧
    Essential (setup s) target extension ∧ Respects (setup s) Eq ∧ CanRetain (setup s) Eq := by
  refine ⟨?_,fun _ _ => rfl,fun _ _ => Or.inl (by intro h; cases h),
    fun _ _ _ a eq => eq ▸ a,fun w p _ => ⟨fun x => w x ∧ p x,fun _ => Iff.rfl⟩⟩
  rintro _ _ ⟨a,rfl,rfl⟩
  refine ⟨fun x => x = some a,rfl,?_,?_⟩
  · cases a <;> rintro _ h <;> cases h
    · exact rfl
    · exact Or.inl (by intro h; cases h)
  · intro f h
    cases a <;> cases f <;> simp_all [profile,nativeFeature,setup,soul,target,together]

theorem return_to_sixth (s : Bool) :
    soul ≠ target ∧ Separable (setup s) soul target := by
  obtain ⟨p,t,_,c,r⟩ := inputs s
  exact real_distinction (x := soul) (y := target) p
    ⟨mind,rfl,rfl⟩ ⟨body,rfl,rfl⟩ opposite_content (Or.inl t)
    (fun _ h => h.symm) (fun _ h => h.symm) c r

-- All actions here are directed at the same target body.
def action (w : World) (x : Agent) := w x ∧ w target ∧ x ≠ target
def impact (w : World) (x : Agent) := action w x ∧ x ≠ soul
def reaches (w : World) (x : Agent) := action w x ∧ (x ≠ soul ∨ together w)

theorem joint :
    action actual soul ∧ impact actual none ∧
    (∀ w x, action w x → impact w x ∨ (x = soul ∧ together w)) ∧
    Mechanical impact impact impact ∧ Physical (setup false) impact impact ∧
    ¬ Mechanical action impact impact ∧
    (∀ w, (setup false).existsAt w soul → ¬ (setup false).has w soul extension) := by
  have p : ∀ w x, impact w x → (setup false).has w x extension :=
    fun _ _ h => Or.inl h.2
  have a : action actual soul := ⟨trivial,trivial,(return_to_sixth false).1⟩
  refine ⟨a,⟨⟨trivial,trivial,by intro h; cases h⟩,by intro h; cases h⟩,
    ?_,fun _ _ h => Or.inl h,⟨p,p⟩,?_,?_⟩
  · intro w x h
    by_cases e : x = soul
    · subst x
      exact Or.inr ⟨rfl,h.1,h.2.1⟩
    exact Or.inl ⟨h,e⟩
  · exact fun k => ((k _ _ a).elim id id).2 rfl
  · rintro _ _ (h|h)
    · exact h rfl
    · exact Bool.noConfusion h.1

-- Hold contact fixed as the primitive manner of action in union.
-- When the soul is absent let the extra mover use surface shape.
def touching (w : World) (x : Agent) := reaches w x ∧ w soul
def surface (w : World) (x : Agent) := impact w x ∧ ¬ w soul
def bare : World := fun x => x ≠ soul

theorem both_ways :
    Mechanical action touching surface ∧ touching actual soul ∧ surface bare none ∧
    Physical (setup true) touching surface ∧ ¬ Physical (setup false) touching surface ∧
    (setup true).has actual soul extension ∧
    ¬ Essential (setup true) soul extension ∧ Separable (setup true) soul target := by
  have a := joint.1
  have t : touching actual soul := ⟨⟨a,Or.inr ⟨trivial,trivial⟩⟩,trivial⟩
  let one : World := fun x => x = soul
  refine ⟨?_,t,?_,⟨?_,fun _ _ h => Or.inl h.1.2⟩,?_,Or.inr ⟨rfl,trivial,trivial⟩,
    ?_,(return_to_sixth true).2⟩
  · intro w x h
    by_cases y : w soul
    · exact Or.inl ⟨⟨h,Or.inr ⟨y,h.2.1⟩⟩,y⟩
    exact Or.inr ⟨⟨h,fun e => y (e ▸ h.1)⟩,y⟩
  · have n : (none : Agent) ≠ soul := by intro h; cases h
    exact ⟨⟨⟨n,Ne.symm a.2.2,by intro h; cases h⟩,n⟩,fun h => h rfl⟩
  · intro w x h
    exact Or.inr ⟨rfl,h.2,h.1.1.2.1⟩
  · intro h
    exact joint.2.2.2.2.2.2 actual trivial (h.1 _ _ t)
  · intro e
    rcases e one rfl with n|k
    · exact n rfl
    · exact a.2.2 (Eq.symm k.2.2)

-- A capacity here means a possible exercise by that same subject.
def canAct (w : World) (x : Agent) := w x ∧ ∃ v, action v x
def keeps (p : World → Agent → Prop) :=
  ∀ (w u : World) x, w x → u x → p w x → p u x

theorem capacity :
    keeps canAct ∧ ¬ keeps action ∧
    (∀ w : World, w soul → ¬ w target → canAct w soul ∧ ¬ action w soul ∧
      ¬ (setup true).has w soul extension) ∧
    ¬ (∀ w x, canAct w x → (setup true).has w x extension) := by
  have test (w : World) (h : w soul) (n : ¬ w target) :
      canAct w soul ∧ ¬ action w soul ∧ ¬ (setup true).has w soul extension := by
    refine ⟨⟨h,actual,joint.1⟩,fun a => n a.2.1,?_⟩
    rintro (x|x)
    · exact x rfl
    · exact n x.2.2
  let u : World := fun x => x = soul
  have h := test u rfl (Ne.symm (return_to_sixth true).1)
  exact ⟨fun _ _ _ _ e a => ⟨e,a.2⟩,
    fun k => h.2.1 (k actual u soul trivial rfl joint.1),test,
    fun k => h.2.2 (k u soul h.1)⟩

theorem two_senses :
    (∀ w x, action w x → (setup true).has w x extension) ∧
    (∀ w x, (setup false).has w x extension → (setup true).has w x extension) ∧
    ¬ (∀ w x, action w x → (setup false).has w x extension) ∧
    Separable (setup false) soul target := by
  refine ⟨mover _ _ _ _ both_ways.1 both_ways.2.2.2.1,?_,?_,(return_to_sixth false).2⟩
  · rintro _ _ (h|h)
    · exact Or.inl h
    · exact False.elim (Bool.noConfusion h.1)
  · exact fun k => objection _ _ _ k joint.2.2.2.2.2.2 ⟨actual,trivial,joint.1⟩

theorem essential_office (m : Creation W O Attribute) (x : O)
    (clearIdea : O → Idea Attribute → Prop) (d : Idea Attribute)
    (power : Productive m clearIdea) (thinking : clearIdea x d) (denial : d.denies extension)
    (faculty : W → O → Prop)
    (essential : ∀ w, m.existsAt w x → faculty w x) :
    ¬ (∀ w, faculty w x → m.has w x extension) := by
  obtain ⟨w,h,c⟩ := power x d thinking
  exact fun k => c.2 extension denial (k w (essential w h))

end Exchange

end Philosophy.Arguments.RealDistinction
end
