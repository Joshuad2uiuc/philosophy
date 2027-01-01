module

public import Philosophy.Arguments.MemoryIdentity.Reconstruction

/-!
# Locke and Reid — Memory and personal identity

Can a tribunal use that inference to identify the boy on the basis of a claimant’s memories or
a dossier?
-/

@[expose] public section
namespace Philosophy.Arguments.MemoryIdentity

namespace Comparison

/-- A world represents a stage of a growing case file. -/
structure Frame (W : Type) where
  next : W → W → Prop
  stay (w : W) : next w w
  join {w v t : W} : next w v → next v t → next w t
variable {W : Type}
abbrev Claim (W : Type) := W → Prop
def up (F : Frame W) (p : Claim W) := ∀ w v, F.next w v → p w → p v
def neg (F : Frame W) (p : Claim W) : Claim W :=
  fun w => ∀ v, F.next w v → ¬p v
def eqv (F : Frame W) (p q : Claim W) : Claim W :=
  fun w => ∀ v, F.next w v → (p v ↔ q v)
def WEM (F : Frame W) :=
  ∀ p, up F p → ∀ w, neg F p w ∨ neg F (neg F p) w

structure File (F : Frame W) where
  report : Bool → Claim W
  trace : Bool → Claim W
  coach : Bool → Claim W
  owner : Bool → Claim W
  says : ∀ b,up F (report b)
  shows : ∀ b,up F (trace b)
  stays : ∀ b,up F (coach b)
  keeps : ∀ b,up F (owner b)

variable {F : Frame W}
def traced (s : File F) (b : Bool) (w : W) := s.report b w ∧ s.trace b w
def protocol (s : File F) (w : W) :=
  ∀ v, F.next w v → ∀ b, traced s b v → neg F (s.coach b) v → s.owner b v
def oneTime (s : File F) := neg F (fun w => s.owner true w ∧ s.owner false w)
def anyOwner (s : File F) : Claim W := fun w => s.owner true w ∨ s.owner false w
def current (s : File F) (w : W) :=
  (∀ b, traced s b w) ∧ oneTime s w ∧ protocol s w ∧
    neg F (eqv F (s.coach true) (s.coach false)) w

theorem unresolved (s : File F) (w : W) (h : current s w) :
    neg F (neg F (anyOwner s)) w := by
  intro v a deny
  have lack : ∀ b, neg F (neg F (s.coach b)) v := by
    intro b t d n
    have f := F.join a d
    have x := h.2.2.1 t f b ⟨s.says _ _ _ f (h.1 b).1,s.shows _ _ _ f (h.1 b).2⟩ n
    apply deny t d
    cases b
    · exact .inr x
    exact .inl x
  have noBoth : ∀ t, F.next v t → s.coach true t → ¬s.coach false t := by
    intro t d l r
    apply h.2.2.2 t (F.join a d)
    exact fun z e => ⟨fun _ => s.stays _ _ _ e r,fun _ => s.stays _ _ _ e l⟩
  apply lack true v (F.stay v)
  intro t d l
  exact lack false t d (fun z e => noBoth z (F.join d e) (s.stays _ _ _ e l))

theorem persists (p : Claim W) : up F (neg F p) :=
  fun _ _ e n t g => n t (F.join e g)
def contested (F : Frame W) (p : Claim W) (u : up F p) : File F where
  report := fun _ _ => True
  trace := fun _ _ => True
  coach := fun b => if b then p else neg F p
  owner := fun b => if b then neg F p else neg F (neg F p)
  says := fun _ _ _ _ => id
  shows := fun _ _ _ _ => id
  stays := by intro b; cases b; exact persists _; exact u
  keeps := by intro b; cases b <;> exact persists _

theorem satisfies (p : Claim W) (u : up F p) (w : W) : current (contested F p u) w := by
  refine ⟨fun _ => ⟨trivial,trivial⟩,?_,?_,?_⟩
  · exact fun v _ h => h.2 v (F.stay v) h.1
  · intro v b i _
    cases i <;> exact id
  intro v _ h
  have notP : neg F p v := by
    intro t e pos
    exact (h t e).mp pos t (F.stay t) pos
  exact notP v (F.stay v) ((h v (F.stay v)).mpr notP)

theorem threshold (G : Frame W) :
    (∀ (s : File G) w, current s w → anyOwner s w) ↔ WEM G := by
  constructor
  · intro all p u w
    exact all _ _ (satisfies p u w)
  intro h s w c
  rcases h _ (s.stays true) w with a|b
  · exact .inl (c.2.2.1 w (G.stay w) true (c.1 _) a)
  right
  apply c.2.2.1 w (G.stay w) false (c.1 _)
  intro v k r
  apply b v k
  intro t e l
  apply c.2.2.2 t (G.join k e)
  exact fun z g => ⟨fun _ => s.stays _ _ _ (G.join e g) r,fun _ => s.stays _ _ _ g l⟩

def fixed (W : Type) : Frame W := ⟨Eq,fun _ => rfl,fun x y => x.trans y⟩
theorem completed (s : File (fixed W)) (w : W) (h : current s w) : anyOwner s w := by
  refine (threshold _).mpr ?_ s w h
  intro p _ v
  by_cases e : p v
  · right
    rintro _ (rfl : _ = _) n
    exact n v rfl e
  left
  rintro _ (rfl : _ = _)
  exact e

def fork : Frame (Option Bool) where
  next w v := w = none ∨ w = v
  stay _ := .inr rfl
  join := by
    rintro _ _ _ (a|rfl) b
    · exact .inl a
    exact b
def left (w : Option Bool) := w = some true
theorem grows : up fork left := by
  rintro w v (a|e) h
  · cases a.symm.trans h
  exact e ▸ h
theorem differing :
    current (contested fork left grows) none ∧ ¬anyOwner (contested fork left grows) none := by
  refine ⟨satisfies ..,?_⟩
  rintro (l|r)
  · exact l (some true) (.inl rfl) rfl
  apply r (some false) (.inl rfl)
  rintro _ (e|rfl) q
  · cases e
  cases q

theorem chain :
    Reconstruction.Admissible Reconstruction.reid (Reconstruction.Linked Reconstruction.reid) ∧
    (∀ r, Reconstruction.Admissible Reconstruction.reid r → r .general .boy) ∧
    ¬Reconstruction.reid.recalls .general .boy := Reconstruction.brave_officer.2

theorem chosen (s : File F) (w : W) (tr : ∀ b, traced s b w) (d : oneTime s w)
    (p : protocol s w) (c : neg F (s.coach true) w) :
    s.owner true w ∧ neg F (s.owner false) w := by
  have h := p w (F.stay w) true (tr true) c
  exact ⟨h,fun v a n => d v a ⟨s.keeps _ _ _ a h,n⟩⟩

theorem positive (s : File F) (w : W) (tr : ∀ b, traced s b w)
    (p : protocol s w) (d : (neg F (s.coach true) w ∧ s.coach false w) ∨
      (neg F (s.coach false) w ∧ s.coach true w)) : anyOwner s w := by
  exact d.elim (fun c => .inl (p w (F.stay w) _ (tr _) c.1))
    (fun c => .inr (p w (F.stay w) _ (tr _) c.1))

def ordinary (c o : Bool → Prop) : File (fixed Unit) where
  report := fun _ _ => True
  trace := fun _ _ => True
  coach := fun i _ => c i
  owner := fun i _ => o i
  says := fun _ _ _ _ => id
  shows := fun _ _ _ _ => id
  stays := fun _ _ _ _ => id
  keeps := fun _ _ _ _ => id

theorem no_information :
    let s := ordinary (fun _ => True) (fun _ => False)
    (∀ i, traced s i ()) ∧ protocol s () ∧ oneTime s () ∧ ¬anyOwner s () := by
  exact ⟨fun _ => ⟨trivial,trivial⟩,fun v _ i _ c => c v rfl trivial,
    fun _ _ h => h.1,fun d => d.elim id id⟩

theorem both_open :
    let s := contested fork left grows
    current s none ∧ (∀ i, ¬ s.coach i none ∧ ¬ neg fork (s.coach i) none) ∧
    ¬anyOwner s none := by
  refine ⟨differing.1,?_,differing.2⟩
  intro i
  cases i
  · exact ⟨fun c => c (some true) (.inl rfl) rfl,
      fun c => differing.2 (.inr c)⟩
  exact ⟨(fun c => by cases c),fun c => differing.2 (.inl c)⟩

theorem clear_example :
    let s := ordinary (fun i => i = false) (fun i => i = true)
    current s () ∧ neg (fixed Unit) (s.coach true) () ∧ s.coach false () ∧
    s.owner true () ∧ neg (fixed Unit) (s.owner false) () := by
  refine ⟨⟨fun _ => ⟨trivial,trivial⟩,?_,?_,?_⟩,?_,rfl,rfl,?_⟩
  · intro _ _ h
    cases h.2
  · intro v _ i _ c
    cases i
    · exact False.elim (c v rfl rfl)
    exact rfl
  · intro v _ h; cases (h v rfl).mpr rfl
  · intro _ _ h; cases h
  intro _ _ h; cases h

def sourceRule (s : File F) (first cert : Bool → Claim W) (w : W) :=
  ∀ t, F.next w t → ∀ i, traced s i t → first i t → cert i t →
    neg F (s.coach i) t → s.owner i t
def automatic (_ : Bool) (_ : W) := True
theorem promotion (s : File F) (w : W) (f c : Bool → Claim W)
    (h : sourceRule s f c w) (t : traced s true w) (first : f true w)
    (auth : c true w) (clear : neg F (s.coach true) w) : s.owner true w :=
  h w (F.stay w) true t first auth clear

theorem bystander (f c : Bool → Claim Unit) (miss : ¬ (f true () ∧ c true ())) :
    let s := ordinary (fun i => i = false) (fun _ => False)
    traced s true () ∧ neg (fixed Unit) (s.coach true) () ∧ oneTime s () ∧
    sourceRule s f c () ∧ ¬s.owner true () := by
  refine ⟨⟨trivial,trivial⟩,?_,fun _ _ h => h.1,?_,id⟩
  · intro _ _ h; cases h
  rintro ⟨⟩ _ i _ first good n
  cases i
  · exact n () rfl rfl
  exact miss ⟨first,good⟩

def silent (_ : Bool) (_ : W) := False
theorem witness_example :
    let s := ordinary (fun i => i = false) (fun _ => False)
    traced s true () ∧ neg (fixed Unit) (s.coach true) () ∧ oneTime s () ∧
    sourceRule s silent automatic () ∧ ¬s.owner true () :=
  bystander silent automatic (fun h => h.1)
theorem promoted_example :
    let s := ordinary (fun i => i = false) (fun i => i = true)
    protocol s () ∧ oneTime s () ∧ traced s true () ∧
    sourceRule s automatic automatic () ∧ neg (fixed Unit) (s.coach true) () ∧
    s.owner true () := by
  have h := clear_example
  exact ⟨h.1.2.2.1,h.1.2.1,h.1.1 _,fun v d i t _ _ => h.1.2.2.1 v d i t,h.2.1,rfl⟩

/-- Documenting a continuous route to the claimant and ruling out a copy
    are separate evidential burdens. They are not definitions of identity. -/
def certified (s : File F) (route copy : Bool → Claim W) (i : Bool) (w : W) :=
  s.trace i w ∧ route i w ∧ neg F (copy i) w
theorem guarded (s : File F) (w : W) (first route copy : Bool → Claim W)
    (rule : sourceRule s first (certified s route copy) w)
    (t : traced s true w) (p : first true w) (r : route true w)
    (ex : neg F (copy true) w) (n : neg F (s.coach true) w) (d : oneTime s w) :
    s.owner true w ∧ neg F (s.owner false) w := by
  have g := promotion s w _ _ rule t p ⟨t.2,r,ex⟩ n
  exact ⟨g,fun y a b => d y a ⟨s.keeps _ _ _ a g,b⟩⟩

theorem transfer_example :
    let s := ordinary (fun i => i = false) (fun _ => False)
    traced s true () ∧ neg (fixed Unit) (s.coach true) () ∧ oneTime s () ∧
    sourceRule s automatic (certified s automatic automatic) () ∧ ¬s.owner true () :=
  bystander _ _ (fun h => h.2.2.2 () rfl trivial)

theorem guard_witness :
    let s := ordinary (fun i => i = false) (fun _ => False)
    traced s true () ∧ neg (fixed Unit) (s.coach true) () ∧ oneTime s () ∧
    sourceRule s silent (certified s automatic silent) () ∧ ¬s.owner true () :=
  bystander _ _ (fun h => h.1)

open Reconstruction Reconstruction.Service
def dossier := ordinary (fun i => i = false) (fun i => i = true)
theorem accepted :
    traced dossier true () ∧ certified dossier automatic silent true () ∧
    neg (fixed Unit) (dossier.coach true) () ∧ oneTime dossier () ∧
    sourceRule dossier automatic (certified dossier automatic silent) () :=
  ⟨promoted_example.2.2.1,⟨trivial,trivial,fun _ _ => id⟩,clear_example.2.1,
    clear_example.1.2.1,fun v d i t _ _ => promoted_example.1 v d i t⟩

theorem through_officer (s : File F) (w : W) (first route copy : Bool → Claim W)
    (rule : sourceRule s first (certified s route copy) w)
    (t : traced s true w) (p : first true w) (r : route true w)
    (ex : neg F (copy true) w) (n : neg F (s.coach true) w) (d : oneTime s w)
    (same : Service → Service → Prop) (eq : Equivalence same)
    (officerBoy : same officer boy)
    (interpret : s.owner true w ↔ same general officer) : same general boy :=
  eq.trans (interpret.mp (guarded s w _ _ _ rule t p r ex n d).1) officerBoy

theorem compatible :
    Linked reid general boy ∧ ¬reid.recalls general boy ∧ dossier.owner true () := by
  have h := accepted
  have law := least reid_consistent
  exact ⟨through_officer dossier () automatic automatic silent h.2.2.2.2
    h.1 trivial trivial h.2.1.2.2 h.2.2.1 h.2.2.2.1 _ law.same
    (law.sufficient rfl) ⟨fun _ => law.sufficient rfl,fun _ => rfl⟩,chain.2.2,rfl⟩

end Comparison

end Philosophy.Arguments.MemoryIdentity
end
