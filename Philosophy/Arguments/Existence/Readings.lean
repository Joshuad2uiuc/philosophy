module

public import Philosophy.Arguments.Existence.Reconstruction

/-!
# Kant — Existence and the ontological proof

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Existence

/-!
## Alternative premises

When does a recurring profile have an actual bearer here?
-/

namespace Alternatives
open Reconstruction
variable {I W F : Type}
def hasMatch (K : I → W → F) (A : Property W I) (x : I) (w v : W) :=
  ∃ y, A y v ∧ K y v = K x w
def actualRec (R : Access W) (K : I → W → F) (A : Property W I) (x : I) (w : W) :=
  ∀ v, R w v → hasMatch K A x w v

def key (x : Bool × Bool) (_ : Bool) := x.1
def missing (x : Bool × Bool) (_ : Bool) := x.1 = false
def changing (x : Bool × Bool) (v : Bool) := x.2 = v

theorem profile_without_instance :
    (∀ v, ∃ y, missing y v) ∧ profileNE every key (true,false) false ∧
    ¬ hasMatch key missing (true,false) false false := by
  refine ⟨fun _ => ⟨(false,false),rfl⟩,
    (recurrence_iff _ _ _ _).mpr (fun _ _ => ⟨(true,false),rfl⟩), ?_⟩
  rintro ⟨y,h,e⟩
  exact Bool.noConfusion ((show y.1 = false from h).symm.trans e)

theorem local_iff (R : Access W) (w : W) :
    (∀ A : Property W (Bool × Bool), (∀ v, ∃ y, A y v) →
      actualRec R (fun y _ => y.1) A (true,false) w →
      hasMatch (fun y _ => y.1) A (true,false) w w) ↔ R w w := by
  constructor
  · intro h
    let A : Property W (Bool × Bool) := fun y v => y.1 = false ∨ R w v
    have support : actualRec R (fun y _ => y.1) A (true,false) w :=
      fun v hv => ⟨(true,false),Or.inr hv,rfl⟩
    obtain ⟨y,hA,e⟩ := h A (fun _ => ⟨(false,false),Or.inl rfl⟩) support
    exact Or.resolve_left hA (fun u => Bool.noConfusion (u.symm.trans e))
  · exact fun r _ _ h => h w r

theorem rotating :
    actualRec every key changing (true,false) false ∧
    ¬ ∃ y, ∀ v, changing y v ∧ key y v = true := by
  refine ⟨fun v _ => ⟨(true,v),rfl,rfl⟩, ?_⟩
  rintro ⟨y,h⟩
  exact Bool.noConfusion ((show y.2 = false from (h false).1).symm.trans (h true).1)

end Alternatives

/-!
## Boundary case

Does actual existence enter through the definition of necessary existence or through
entailment?
-/

namespace Boundary
open Reconstruction
variable {W I : Type} {P : Positive W I}

def actualNE (e : Property W I) : Property W I :=
  fun x w => ∀ p, ess Eq p x w → ∀ v, w = v → ∃ y, p y v ∧ e y v

def guarded (e : Property W I) (pos : Positive W I) :=
  ∀ p q w, pos p w → (∀ x, e x w → p x w → q x w) → pos q w

theorem local_ne (e : Property W I) (x : I) (w : W) :
    actualNE e x w ↔ e x w := by
  constructor
  · intro h
    obtain ⟨y,⟨eq,_⟩,p⟩ := h _ (point_essence Eq x w) w rfl
    exact eq.symm ▸ p
  · rintro h _ a _ rfl
    exact ⟨x,a.1,h⟩

theorem guarded_witness (e : Property W I) (a : A1a P) (b : A3 P)
    (c : guarded e P) (w : W) : positedG P e w := by
  apply Classical.byContradiction
  intro h
  exact a _ w (c (G P) (neg (G P)) w (b w)
    (fun x p g _ => h ⟨x,g,p⟩)) (b w)

theorem comparison (e : Property W I) (s : Scott Eq P) :
    (valid (P (actualNE e)) ↔ valid (positedG P e)) ∧
    (guarded e P ↔ valid (positedG P e)) := by
  have useG : ∀ w x, G P x w → ∀ p, p x w → P p w := by
    intro w x gx p px
    exact Classical.byContradiction fun n => gx _ (s.a1b _ _ n) px
  constructor
  · constructor
    · intro h w
      obtain ⟨v,rfl,x,g⟩ := t1 s.a1a s.a2 _ w (s.a3 w)
      exact ⟨x,g,(local_ne _ _ _).mp (g _ (h _))⟩
    · intro h w
      obtain ⟨x,g,p⟩ := h w
      exact useG w x g _ ((local_ne _ _ _).mpr p)
  · refine ⟨fun h => guarded_witness e s.a1a s.a3 h,?_⟩
    intro h p q w hp link
    obtain ⟨x,g,a⟩ := h w
    exact useG w x g q (link x a (g p hp))

theorem withdrawal :
    A5 Eq herePositive ∧
    valid (herePositive (actualNE (onlyBalance 1))) ∧
    guarded (onlyBalance 1) herePositive ∧
    ¬ valid (herePositive (actualNE (onlyBalance 100))) ∧
    ¬ guarded (onlyBalance 100) herePositive := by
  obtain ⟨sc,_,facts⟩ := ledger_contrast
  obtain ⟨d,g⟩ := comparison (onlyBalance 1) sc
  obtain ⟨d',g'⟩ := comparison (onlyBalance 100) sc
  have ok := fun w => (facts w).2.2.2.1
  have bad := (facts false).2.2.2.2
  exact ⟨sc.a5,d.mpr ok,g.mpr ok,fun h => bad (d'.mp h false),
    fun h => bad (g'.mp h false)⟩

end Boundary

/-!
## Related arguments

If every required essence has an actual instance, is the instance of the very description with
which the proof began?
-/

namespace Exchange

open Reconstruction
variable {W I F : Type} {R : Access W} {P : Positive W I}

structure Base (R : Access W) (P : Positive W I) : Prop where
  consistency : A1a P
  complete : A1b P
  closes : A2 R P
  deity : A3 P
  persists : A4 R P
  converse : B R

theorem positive_at (a : A1b P) {x : I} {w : W} (gx : G P x w)
    (q : Property W I) (holds : q x w) : P q w :=
  Classical.byContradiction fun no => gx _ (a q w no) holds

theorem essence (a : A1b P) (d : A4 R P) {x : I} {w : W}
    (gx : G P x w) : ess R (G P) x w :=
  ⟨gx,fun q h v e _ gy => gy q (d q _ (positive_at a gx q h) v e)⟩

def actualNE (r : Access W) (e : Property W I) : Property W I :=
  fun x w => ∀ q, ess r q x w → ∀ v, r w v → ∃ y, q y v ∧ e y v

theorem original (b : Base R P) (e : Property W I) (i : I) :
    (A5 R P ↔ WithUniversalException P) ∧
    (valid (P (actualNE R e)) → valid (positedG P e)) := by
  refine ⟨(bridge_iff_a5 i b.consistency b.complete b.closes
    b.deity b.persists b.converse).symm,?_⟩
  intro a w
  obtain ⟨v,r,x,g⟩ := t1 b.consistency b.closes _ w (b.deity w)
  exact g _ (a v) _ (essence b.complete b.persists g) w (b.converse _ _ r)

variable (key : I → W → F) (e : Property W I)
def liftQ (q : F → Prop) : Property W I := fun x w => q (key x w)
def profile (r : Access W) : Property W I :=
  fun x w => ∀ q, profileEss r key q x w →
    ∀ v, r w v → ∃ y, liftQ key q y v ∧ e y v

theorem matching (r : Access W) (x : I) (w : W) :
    profile key e r x w ↔ ∀ v, r w v → ∃ y, key y v = key x w ∧ e y v := by
  constructor
  · intro h
    exact h (fun f => f = key x w)
      ⟨rfl,fun q hq _ _ _ same => Eq.mpr (congrArg q same) hq⟩
  · intro h q hq v r
    obtain ⟨y,eq,ey⟩ := h _ r
    exact ⟨y,Eq.mpr (congrArg q eq) hq.1,ey⟩

def resembles (pos : Positive W I) : Property W I :=
  fun x w => ∀ q, pos (liftQ key q) w → liftQ key q x w

def held (pos : Positive W I) := ∀ w, ∃ x, resembles key pos x w ∧ e x w
def localTests (pos : Positive W I) :=
  ∀ q w, pos (liftQ key q) w → ∃ x, liftQ key q x w ∧ e x w

theorem qualitative (b : Base R P) :
    (valid (P (profile key e R)) → held key e P) ∧
    (held key e P → localTests key e P) ∧
    (localTests key e P → valid (P (profile key e R))) := by
  refine ⟨?_,?_,?_⟩
  · intro a w
    obtain ⟨v,r,x,g⟩ := t1 b.consistency b.closes _ w (b.deity w)
    obtain ⟨y,eq,ey⟩ := (matching key e _ _ _).mp (g _ (a v)) w (b.converse _ _ r)
    exact ⟨y,fun q h => Eq.mpr (congrArg q eq)
      (g _ (b.persists _ w h v r)),ey⟩
  · intro h q w p
    obtain ⟨x,g,t⟩ := h w
    exact ⟨x,g _ p,t⟩
  · intro h w
    obtain ⟨v,r,x,g⟩ := t1 b.consistency b.closes _ w (b.deity w)
    refine b.persists _ v (positive_at b.complete g _ ?_) _ (b.converse _ _ r)
    apply (matching _ _ _ _ _).mpr
    intro u k
    let f := fun t => t = key x v
    exact h f u (b.persists _ _ (positive_at b.complete g (liftQ key f) rfl) u k)

def admissible (pos : Positive W I) :=
  ∃ q, ∀ x w, G pos x w ↔ liftQ key q x w

theorem restore (b : Base R P) (express : admissible key P)
    (a : valid (P (profile key e R))) : valid (positedG P e) ∧ Diagonal R := by
  obtain ⟨q,hq⟩ := express
  have ok : valid (positedG P e) := by
    intro w
    obtain ⟨v,r,x,g⟩ := t1 b.consistency b.closes _ w (b.deity w)
    obtain ⟨y,h,ey⟩ := (matching key e _ _ _).mp (g _ (a v)) w (b.converse _ _ r)
    exact ⟨y,(hq y w).mpr (Eq.mpr (congrArg q h) ((hq x v).mp g)),ey⟩
  refine ⟨ok,?_⟩
  intro w v
  obtain ⟨x,g,_⟩ := ok w
  constructor
  · intro r
    obtain ⟨y,t,_⟩ := ok v
    exact (t _ (b.persists _ w (positive_at b.complete g (point x w) ⟨rfl,rfl⟩) v r)).2
  · rintro rfl
    obtain ⟨u,r,y,t⟩ := t1 b.consistency b.closes _ w (b.deity w)
    have eq := (t _ (b.persists _ w
      (positive_at b.complete g (point x w) ⟨rfl,rfl⟩) u r)).2
    exact eq.symm ▸ r

def Guard (r : Access W) (pos : Positive W I) :=
  ∀ p q w, pos p w → (∀ v, r w v → ∀ x, e x v → p x v → q x v) → pos q w

theorem possible (a : A1a P) (c : A3 P) (g : Guard e R P) :
    valid (dia R (positedG P e)) := by
  intro w
  apply Classical.byContradiction
  intro no
  exact a _ w (g (G P) (neg (G P)) w (c w)
    (fun v r x h gx _ => no ⟨v,r,x,gx,h⟩)) (c w)

def group (n : Nat) (_ : Bool) : Bool := decide (n ≤ 2)
def record (u v n : Nat) (w : Bool) := n = if w then u else v

theorem background :
    Base every awayPositive ∧ ¬A5 every awayPositive ∧
    ¬ WithUniversalException awayPositive ∧ ¬ ex (G awayPositive) false := by
  obtain ⟨a,b,c,d,h,k,n,_,m,z,_⟩ := without_a5
  exact ⟨⟨a,b,c,d,h,k⟩,n,z,m⟩

theorem comparison (u v : Nat) :
    (Guard (record u v) every awayPositive ↔ u = 1) ∧
    (valid (awayPositive (profile group (record u v) every)) ↔ u ≤ 2 ∧ v ≤ 2) ∧
    ¬ valid (awayPositive (actualNE every (record u v))) := by
  have b := background.1
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun h => background.2.2.2
    (let ⟨x,g,_⟩ := (original b (record u v) 1).2 h false; ⟨x,g⟩)⟩
  · intro g
    obtain ⟨w,_,x,h,t⟩ := possible _ b.consistency b.deity g true
    obtain ⟨rfl,rfl⟩ := h (point 1 true) ⟨rfl,rfl⟩
    exact t.symm
  · rintro rfl p q _ pos entail
    exact entail true trivial 1 rfl pos
  · intro a
    have f := (matching group _ every 1 true).mp (a true)
    obtain ⟨i,hi,t⟩ := f true trivial
    obtain ⟨j,hj,s⟩ := f false trivial
    change i = u at t
    change j = v at s
    subst i
    subst j
    simpa [group] using And.intro hi hj
  · rintro ⟨a,c⟩ _
    apply (matching group _ every 1 true).mpr
    intro w _
    cases w
    · exact ⟨v,by simp [group,c],rfl⟩
    · exact ⟨u,by simp [group,a],rfl⟩

theorem rotation :
    let t := record 1 2
    Guard t every awayPositive ∧ held group t awayPositive ∧
    localTests group t awayPositive ∧ ¬(∃ n, ∀ w, t n w) ∧
    SortsAt (profile group t every) false ∧
    ¬admissible group awayPositive ∧
    ¬positedG awayPositive t false ∧
    (∀ n w, G awayPositive n w → ess every (G awayPositive) n w) := by
  have b := background.1
  have a := (comparison 1 2).2.1.mpr (by decide)
  have h := qualitative group (record 1 2) b
  refine ⟨(comparison 1 2).1.mpr rfl,h.1 a,h.2.1 (h.1 a),?_,
    ⟨1,3,?_,?_⟩,?_,fun ⟨n,g,_⟩ => background.2.2.2 ⟨n,g⟩,
    fun _ _ => essence b.complete b.persists⟩
  · rintro ⟨n,e⟩
    have eq : (1 : Nat) = 2 := (e true).symm.trans (e false)
    contradiction
  · apply (matching _ _ _ _ _).mpr
    intro w _
    cases w
    · exact ⟨2,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
  · intro k
    obtain ⟨n,v,y⟩ := (matching _ _ _ _ _).mp k true trivial
    change n = 1 at y
    subst n
    cases v
  · intro k
    exact Bool.false_ne_true (((restore _ _ b k a).2 false true).mp trivial)

theorem fixed_description :
    let q := fun n (_ : Bool) => n = 1
    let t := onlyBalance 1
    let b := herePositive
    Base Eq b ∧ admissible q b ∧ valid (b (profile q t Eq)) ∧
    valid (positedG b t) ∧ ¬ valid (b (profile q (onlyBalance 100) Eq)) := by
  obtain ⟨s,_,facts⟩ := ledger_contrast
  have b : Base Eq herePositive := ⟨s.a1a,s.a1b,s.a2,s.a3,s.a4,fun _ _ => Eq.symm⟩
  let k := fun n (_ : Bool) => n = 1
  have a : admissible k herePositive := by
    refine ⟨id,fun n w => ⟨fun h => h (fun i _ => i = 1) rfl,?_⟩⟩
    intro e
    change n = 1 at e
    subst n
    exact fun _ i => i
  refine ⟨b,a,?_,fun w => (facts w).2.2.2.1,fun h =>
    (facts false).2.2.2.2 ((restore _ _ b a h).1 false)⟩
  intro w
  exact (matching k _ Eq 1 w).mpr (by rintro _ rfl; exact ⟨1,rfl,rfl⟩)

theorem substitute :
    let t := onlyBalance 2
    Scott Eq herePositive ∧ valid (herePositive (profile group t Eq)) ∧
    ¬admissible group herePositive ∧ (∀ w, ¬positedG herePositive t w) ∧
    ¬ valid (herePositive (actualNE Eq t)) ∧ ¬Guard t Eq herePositive := by
  have b := fixed_description.1
  have a : valid (herePositive (profile group (onlyBalance 2) Eq)) :=
    fun w => (matching group _ Eq 1 w).mpr (by rintro _ rfl; exact ⟨2,rfl,rfl⟩)
  have no (w : Bool) : ¬positedG herePositive (onlyBalance 2) w := by
    rintro ⟨n,g,h⟩
    have bad : (1:Nat) = 2 := (g _ (show herePositive (onlyBalance 1) w from rfl)).symm.trans h
    contradiction
  refine ⟨ledger_contrast.1,a,fun h => no false ((restore _ _ b h a).1 false),no,
    fun h => no false ((original b _ 1).2 h false),?_⟩
  intro g
  obtain ⟨w,_,p⟩ := possible _ b.consistency b.deity g false
  exact no w p

end Exchange

end Philosophy.Arguments.Existence
end
