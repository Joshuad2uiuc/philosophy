module

public import Philosophy.Arguments.MasterArgument.Reconstruction

/-!
# Berkeley — The Master Argument

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.MasterArgument

/-!
## Alternative premises

Can a purely sensory denial isolate an unattended scene?
-/

namespace Alternatives
open Reconstruction
variable {W F M : Type} (m : Frame W M) (f : W → F → Prop)
def signed (w : W) (s : F × Bool) := if s.2 then f w s.1 else ¬ f w s.1
def duplicates := ∀ w, m.present w → ∃ v, m.present v ∧ Seen m v ∧ ∀ a, f w a ↔ f v a

theorem copy (d : duplicates m f) : NoDescription m (Sensory (signed f)) := by
  apply (sensory_iff _).mpr
  intro w hw fs fits
  obtain ⟨v,hv,s,eq⟩ := d w hw
  refine ⟨v,hv,s,?_⟩
  rintro ⟨a,b⟩ h
  have e := fits _ h
  cases b <;> simp_all [signed]

theorem finite (fs : List F) (all : ∀ a, a ∈ fs) :
    NoDescription m (Sensory (signed f)) ↔ duplicates m f := by
  classical
  refine ⟨?_,copy m f⟩
  intro h w hw
  let lit := fun a => (a,decide (f w a))
  have fit : Matches (signed f) w (fs.map lit) := by
    intro s hs
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs
    by_cases p : f w a <;> simp [signed,lit,p]
  obtain ⟨v,hv,sv,yes⟩ := (sensory_iff _).mp h w hw _ fit
  refine ⟨v,hv,sv,fun a => ?_⟩
  have t := yes (lit a) (List.mem_map.mpr ⟨a,all a,rfl⟩)
  by_cases p : f w a <;> simp [signed,lit,p] at t ⊢ <;> exact t

def woods : Frame (Bool × Bool) Unit := ⟨fun _ => True,fun w _ => w.1 = true ∧ w.2 = true⟩
def printHere (w : Bool × Bool) (_ : Unit) := w.1 = true

theorem footprint : NoDescription woods (Sensory printHere) ∧
    ¬ NoDescription woods (Sensory (signed printHere)) ∧
    ∃ w, printHere w () ∧ Alone woods w := by
  refine ⟨(sensory_iff _).mpr ?_,?_,⟨(true,false),rfl,trivial,?_⟩⟩
  · exact fun _ _ _ _ => ⟨(true,true),trivial,⟨(),rfl,rfl⟩,fun _ _ => rfl⟩
  · intro h
    obtain ⟨_,_,⟨_,x,_⟩,eq⟩ :=
      (finite woods printHere [()] (by simp)).mp h (false,false) trivial
    exact Bool.false_ne_true ((eq ()).mpr x)
  · exact fun h => Bool.false_ne_true h.choose_spec.2

theorem exact_park : NoDescription park (Sensory (signed leaves)) ∧ ¬ Ideal park :=
  ⟨copy _ _ (fun _ _ => ⟨true,trivial,⟨(),rfl⟩,fun _ => Iff.rfl⟩),park_gap.2.1⟩
theorem infinite : NoDescription limitFrame (Sensory (signed marks)) ∧
    ¬ duplicates limitFrame marks := by
  refine ⟨(sensory_iff _).mpr ?_,?_⟩
  · intro w hw fs h
    cases w with
    | some k => exact ⟨some k,hw,⟨(),k,rfl⟩,h⟩
    | none =>
      have all : Matches marks none (fs.map Prod.fst) := fun _ _ => trivial
      obtain ⟨v,hv,s,fit⟩ := (sensory_iff _).mp finite_without_total.1 none hw _ all
      refine ⟨v,hv,s,?_⟩
      rintro ⟨n,b⟩ mem
      cases b
      · exact False.elim ((show ¬ marks none n from h _ mem) trivial)
      · exact fit n (List.mem_map.mpr ⟨_,mem,rfl⟩)
  · intro d
    obtain ⟨v,_,s,eq⟩ := d none trivial
    exact finite_without_total.2 ⟨v,s,fun n => (eq n).mp trivial⟩

end Alternatives

/-!
## Boundary case

Does putting the thinker in the imagined park guarantee perception of this tree?
-/

namespace Boundary
open Reconstruction

-- true is the target tree, false the other tree and the thinker.
-- false as scene is the represented park, true the occasion of thought.
def tree (visitor object : Bool) : Frame Bool Bool where
  present _ := True
  attends scene mind :=
    (mind = false ∧ (object = false ∨ scene = true)) ∨
    (mind = true ∧ object = true ∧ visitor = true)

def imagining (visitor : Bool) : Act (tree visitor true) :=
  ⟨true,false,.inl ⟨rfl,.inr rfl⟩,fun w => w = false,⟨false,rfl⟩,fun _ _ => trivial⟩

theorem viewpoint (v : Bool) :
    ¬ Alone (tree v true) (imagining v).here ∧
    Says (imagining v) (fun w => (tree v false).attends w (imagining v).thinker) ∧
    ¬ Says (imagining v) (fun w => (tree v true).attends w (imagining v).thinker) := by
  refine ⟨act_constraint _,fun _ _ => .inl ⟨rfl,.inl rfl⟩,fun h => ?_⟩
  have bad := h false rfl
  simp [tree,imagining] at bad

theorem object_gap :
    Says (imagining false) (Alone (tree false true)) ∧
    ¬ Ideal (tree false true) ∧
    NoDescription (tree false true) (Sensory leaves) ∧
    ¬ (∃ p, Sensory leaves p ∧ Realizes (imagining false) p) := by
  have alone : Alone (tree false true) false := by
    refine ⟨trivial,?_⟩
    simp [Seen,tree]
  have says : Says (imagining false) (Alone (tree false true)) := by
    intro w h; change w = false at h; subst w; exact alone
  have ban : NoDescription (tree false true) (Sensory leaves) :=
    (sensory_iff _).mpr (fun _ _ _ h =>
      ⟨true,trivial,⟨false,.inl ⟨rfl,.inr rfl⟩⟩,h⟩)
  exact ⟨says, fun h => alone.2 (h false trivial), ban,
    fun form => (acts_iff (imagining false).thought _).mp ban _ form says⟩

theorem second_mind :
    (∀ x, Ideal (tree true x)) ∧
    ¬ (∃ a, ∀ x, (tree true x).attends false a) ∧
    Says (imagining true) (Seen (tree true true)) ∧
    ¬ Says (imagining true) (Alone (tree true true)) := by
  have all : ∀ x, Ideal (tree true x) := by
    intro x w _
    cases x
    · exact ⟨false,.inl ⟨rfl,.inl rfl⟩⟩
    · exact ⟨true,.inr ⟨rfl,rfl,rfl⟩⟩
  refine ⟨all,?_,fun w _ => all _ w trivial,?_⟩
  · rintro ⟨a,h⟩
    cases a
    · have bad := h true; simp [tree] at bad
    · have bad := h false; simp [tree] at bad
  · exact fun h => (h false rfl).2 (all _ false trivial)

def possibleReturn (R : Bool → Bool → Prop) : Prop :=
  ∀ w, ∃ u, R w u ∧ (tree false true).attends u false

theorem return_test :
    possibleReturn (fun _ u => u = true) ∧ ¬ possibleReturn Eq ∧
    Alone (tree false true) false := by
  have a := object_gap.1 false rfl
  refine ⟨fun _ => ⟨true,rfl,.inl ⟨rfl,.inr rfl⟩⟩, ?_, a⟩
  intro h
  obtain ⟨_,rfl,atTree⟩ := h false
  exact a.2 ⟨_,atTree⟩

def extend {W Mind : Type} (m : Frame W Mind) (extra : W → Prop) :
    Frame W (Option Mind) where
  present := m.present
  attends w a := match a with
    | some b => m.attends w b
    | none => extra w

theorem extension_test {W Mind : Type} (m : Frame W Mind) (extra : W → Prop) :
    Ideal (extend m extra) ↔ ∀ w, Alone m w → extra w := by
  constructor
  · intro h w a
    obtain ⟨x,view⟩ := h w a.1
    cases x with
    | none => exact view
    | some b => exact (a.2 ⟨b,view⟩).elim
  · intro h w p
    by_cases seen : Seen m w
    · obtain ⟨x,view⟩ := seen
      exact ⟨some x,view⟩
    · exact ⟨none,h w ⟨p,seen⟩⟩

theorem spirit_control (extra : Bool → Prop) :
    Ideal (extend (tree false true) extra) ↔ extra false := by
  rw [extension_test]
  constructor
  · exact fun h => h false return_test.2.2
  · intro h w a
    cases w
    · exact h
    · exact (a.2 ⟨false,.inl ⟨rfl,.inr rfl⟩⟩).elim

theorem unrestricted :
    Ideal (extend (tree false true) (fun _ => True)) ∧
    ¬ Ideal (extend (tree false true) (fun w => w = true)) ∧
    ¬ Seen (tree false true) false :=
  ⟨(spirit_control _).mpr trivial, fun h => (by cases (show false = true from (spirit_control _).mp h)),
    return_test.2.2.2⟩
end Boundary

/-!
## Related arguments

If returning would always bring back the sensations, can an image specify the object's
existence without any perceiver?
-/

namespace Exchange

open Reconstruction
variable {W M F : Type}

def MaySee (m : Frame W M) (a : M) (r : W → W → Prop) :=
  ∀ w, m.present w → ∃ u, r w u ∧ m.present u ∧ m.attends u a

def WouldSee (m : Frame W M) (a : M) (r : W → W → Prop) :=
  ∀ w, m.present w → (∃ u, r w u) ∧ ∀ u, r w u → m.present u ∧ m.attends u a

def Stable (f : W → F → Prop) (r : W → W → Prop) :=
  ∀ w u, r w u → ∀ i, f w i ↔ f u i

theorem conditional (m : Frame W M) (a : M) (r : W → W → Prop) (h : WouldSee m a r) :
    MaySee m a r := by
  intro w e
  obtain ⟨⟨u,t⟩,all⟩ := h w e
  exact ⟨u,t,all u t⟩

theorem route_gap :
    MaySee park () (fun _ _ => True) ∧
    ¬ WouldSee park () (fun _ _ => True) ∧
    NoDescription park (Sensory leaves) ∧ ¬ Ideal park := by
  refine ⟨fun _ _ => ⟨true,trivial,trivial,rfl⟩,?_,park_gap.1,park_gap.2.1⟩
  intro h
  exact Bool.noConfusion (((h true trivial).2 false trivial).2)

theorem pictures (m : Frame W M) (a : M) (r : W → W → Prop) (f : W → F → Prop)
    (h : MaySee m a r) (k : Stable f r) : NoDescription m (Sensory f) := by
  apply (sensory_iff f).mpr
  intro w e fs fit
  obtain ⟨u,t,p,y⟩ := h w e
  exact ⟨u,p,⟨_,y⟩,fun i mem => (k w u t i).mp (fit _ mem)⟩

def visit (_ u : Bool) := u = true
def unbroken (w : Bool) (_ : Unit) := w = false

theorem disturbed :
    WouldSee park () visit ∧ Stable leaves visit ∧
    ¬ Stable unbroken visit ∧ ¬ NoDescription park (Sensory unbroken) := by
  refine ⟨fun _ _ => ⟨⟨true,rfl⟩,fun _ h => ⟨trivial,h⟩⟩,fun _ _ _ _ => Iff.rfl,
    fun s => Bool.noConfusion ((s false true rfl ()).mp rfl),?_⟩
  intro ban
  obtain ⟨u,_,⟨_,e⟩,k⟩ := (sensory_iff _).mp ban false trivial [()] (fun _ _ => rfl)
  exact Bool.noConfusion ((k () (List.Mem.head _)).symm.trans e)

inductive Report (F : Type) where
  | feature (i : F)
  | neg (p : Report F)
  | both (p q : Report F)
  | back (p : Report F)

def reads (f : W → F → Prop) (r : W → W → Prop) (w : W) : Report F → Prop
  | .feature i => f w i
  | .neg p => ¬ reads f r w p
  | .both p q => reads f r w p ∧ reads f r w q
  | .back p => ∀ v, r w v → reads f r v p

def reports (f : W → F → Prop) (r : W → W → Prop) (p : W → Prop) :=
  ∃ d, ∀ w, p w ↔ reads f r w d

theorem preserved (m : Frame W M) (a : M) (r : W → W → Prop) (f : W → F → Prop)
    (h : WouldSee m a r) (k : Stable f r) (d : Report F)
    (w u : W) (e : m.present w) (t : r w u) :
    reads f r w d ↔ reads f r u d := by
  induction d generalizing w u with
  | feature i => exact k w u t i
  | neg _ ih => exact not_congr (ih _ _ e t)
  | both _ _ ih jh => exact and_congr (ih _ _ e t) (jh _ _ e t)
  | back p ih =>
    have b (x) (v : m.present x) : reads f r x (.back p) ↔ reads f r x p := by
      obtain ⟨⟨z,l⟩,_⟩ := h x v
      exact ⟨fun all => (ih _ _ v l).mpr (all z l),
        fun atX y rxy => (ih _ _ v rxy).mp atX⟩
    exact (b w e).trans ((ih _ _ e t).trans (b u ((h w e).2 _ t).1).symm)

theorem dynamic (m : Frame W M) (a : M) (r : W → W → Prop) (f : W → F → Prop)
    (h : WouldSee m a r) (k : Stable f r) : NoDescription m (reports f r) := by
  rintro _ ⟨d,l⟩ ⟨w,e,p⟩ alone
  obtain ⟨u,t,v,y⟩ := conditional _ _ _ h _ e
  have fit := (preserved _ _ _ _ h k d _ _ e t).mp ((l w).mp p)
  exact (alone u v ((l u).mpr fit)).2 ⟨_,y⟩

-- Time and whether the observer is in the room vary independently.
def room (lit : Nat → Prop) : Frame (Nat × Bool) Unit :=
  ⟨fun _ => True,fun w _ => w.2 = true ∧ lit w.1⟩
def enter (w v : Nat × Bool) := v = (w.1,true)
def paper (_ : Nat × Bool) (white : Bool) := white = true

theorem interval (lit : Nat → Prop) :
    WouldSee (room lit) () enter ↔ ∀ t, lit t := by
  constructor
  · intro h t
    exact (((h (t,false) trivial).2 _ rfl).2).2
  · intro h w _
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ rfl
    exact ⟨trivial,rfl,h _⟩

theorem interruption :
    (room (fun t => t ≠ 1)).attends (0,true) () ∧
    (room (fun t => t ≠ 1)).attends (2,true) () ∧
    ¬ WouldSee (room (fun t => t ≠ 1)) () enter ∧
    NoDescription (room (fun t => t ≠ 1)) (Sensory paper) := by
  refine ⟨⟨rfl,by change 0 ≠ 1; decide⟩,⟨rfl,by change 2 ≠ 1; decide⟩,
    fun h => (interval _).mp h 1 rfl,?_⟩
  exact (sensory_iff _).mpr (fun _ _ _ fit =>
    ⟨(0,true),trivial,⟨(),rfl,by change 0 ≠ 1; decide⟩,fit⟩)

theorem same_time :
    let m := room (fun _ => True)
    WouldSee m () enter ∧ (∀ t, Alone m (t,false)) ∧
    NoDescription m (Sensory paper) ∧ NoDescription m (reports paper enter) ∧
    ¬ NoDescription m (fun p => Sensory paper p ∨ p = fun w => ¬ Seen m w) := by
  have h := (interval (fun _ => True)).mpr (fun _ => trivial)
  have s : Stable paper enter := fun _ _ _ _ => Iff.rfl
  have off : ∀ t, Alone (room (fun _ => True)) (t,false) :=
    fun _ => ⟨trivial,fun ⟨_,e⟩ => Bool.noConfusion e.1⟩
  exact ⟨h,off,pictures _ _ _ _ (conditional _ _ _ h) s,dynamic _ _ _ _ h s,
    fun ban => (off 0).2 ((with_absence_test _).mp ban _ trivial)⟩

-- Every positive patch gets a successful visit, even though a
-- visit to the initially clear walkway leaves a print.
def print (w : Bool) (_ : Unit) := w = true

theorem trace :
    WouldSee park () visit ∧
    (∀ w fs, Matches print w fs → ∃ u, visit w u ∧ park.attends u () ∧ Matches print u fs) ∧
    NoDescription park (Sensory print) ∧ ¬ NoDescription park (reports print visit) ∧
    (∃ p, reports print visit p ∧ Realizes explicit p) ∧ Says explicit (Alone park) := by
  have matchAny : ∀ w fs, Matches print w fs →
      ∃ u, visit w u ∧ park.attends u () ∧ Matches print u fs :=
    fun _ _ _ => ⟨true,rfl,rfl,fun _ _ => rfl⟩
  have pos : NoDescription park (Sensory print) :=
    (sensory_iff _).mpr (fun w _ fs h => by
      obtain ⟨u,_,yes,k⟩ := matchAny w fs h
      exact ⟨u,trivial,⟨_,yes⟩,k⟩)
  have act : ∃ p, reports print visit p ∧ Realizes explicit p := by
    refine ⟨fun w => ¬ print w (),⟨.neg (.feature ()),fun _ => Iff.rfl⟩,?_⟩
    intro u
    cases u <;> simp [explicit,park,print]
  have a := park_acts.2.2.1
  exact ⟨disturbed.1,matchAny,pos,fun ban =>
    (acts_iff explicit.thought _).mp ban _ act a,act,a⟩

def outside (t : Nat) : Act (room (fun _ => True)) :=
  ⟨(t,true),(),⟨rfl,trivial⟩,fun w => w = (t,false),⟨_,rfl⟩,fun _ _ => trivial⟩

theorem imagined (t : Nat) :
    Says (outside t) (Alone (room (fun _ => True))) ∧
    ¬ ∃ p, reports paper enter p ∧ Realizes (outside t) p := by
  have empty : Says (outside t) (Alone (room (fun _ => True))) := by
    rintro _ rfl
    exact same_time.2.1 t
  exact ⟨empty,fun act =>
    (acts_iff (outside t).thought _).mp same_time.2.2.2.1 _ act empty⟩

end Exchange

end Philosophy.Arguments.MasterArgument
end
