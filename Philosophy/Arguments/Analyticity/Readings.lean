module

public import Philosophy.Arguments.Analyticity.Reconstruction

/-!
# Quine — The attack on analyticity

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Analyticity

/-!
## Alternative premises

Can an inhabited population make exclusion look like synonymy?
-/

namespace Alternatives
open Reconstruction Reconstruction.Lexicon Reconstruction.Lexicon.Word
variable {D : Type}

def admissible (v : Reading Word D) : Prop :=
  (∀ x, v U x ↔ v man x ∧ ¬ v married x) ∧
  (∀ x, v bachelor x → v man x ∧ ¬ v married x) ∧
  (∃ x, v bachelor x) ∧ ∃ x, v married x

def third (D : Type) := ∃ x y z : D, x ≠ y ∧ x ≠ z ∧ y ≠ z

def split (x y : D) : Reading Word D
  | man, _ => True
  | married, d => d = y
  | bachelor, d => d = x
  | U, d => d ≠ y
  | _, _ => False

theorem admits (x y : D) (ne : x ≠ y) : admissible (split x y) :=
  ⟨fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩,
   fun _ e => ⟨trivial, fun h => ne (Eq.trans (Eq.symm e) h)⟩, ⟨x,rfl⟩,y,rfl⟩

theorem threshold :
    AnalyticEq (admissible (D:=D)) bachelor U ↔ ¬ third D := by
  constructor
  · rintro h ⟨x,y,z,xy,xz,yz⟩
    exact xz (Eq.symm ((h _ (admits x y xy) z).mpr (Ne.symm yz)))
  · rintro small v ⟨u,b,⟨x,bx⟩,y,my⟩ z
    refine ⟨fun h => (u z).mpr (b z h),?_⟩
    intro hz
    apply Classical.byContradiction
    intro no
    exact small ⟨x,y,z,fun e => (b x bx).2 (e.symm ▸ my),
      fun e => no (e ▸ bx), fun e => ((u z).mp hz).2 (e ▸ my)⟩

theorem two : admissible actual ∧
    Substitute admissible actual (fun _ => True) bachelor U := by
  have a : admissible actual :=
    ⟨fits.1,fun x h => (fits.1 x).mp ((fits.2 x).mp h),⟨true,rfl⟩,false,rfl⟩
  refine ⟨a,(rich a _ _).mpr (threshold.mpr ?_)⟩
  rintro ⟨x,y,z,h,i,j⟩
  cases x <;> cases y <;> cases z <;> simp_all

def wider : Reading Word (Fin 3)
  | man, _ => True
  | married, x => x = 1
  | U, x | bachelor, x => x ≠ 1
  | _, _ => False

theorem three :
    admissible wider ∧ Agree wider bachelor U ∧
    ¬ Substitute admissible wider (fun _ => True) bachelor U := by
  have a : admissible wider :=
    ⟨fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩,
      fun _ h => ⟨trivial,h⟩,⟨0,by unfold wider; decide⟩,1,rfl⟩
  refine ⟨a,fun _ => Iff.rfl,?_⟩
  rw [rich a,threshold]
  exact fun no => no ⟨0,1,2,by decide,by decide,by decide⟩
end Alternatives

/-!
## Boundary case

If neither candidate word may remain fixed, can necessity still separate accidental agreement
from synonymy?
-/

namespace Boundary
open Reconstruction Reconstruction.Lexicon Reconstruction.Lexicon.Word
variable {T D : Type}
def free (x y : T) : Context T → Prop
  | .hole _ => True
  | .fixed t _ => t ≠ x ∧ t ≠ y
  | .neg p | .must p | .all _ p => free x y p
  | .both p q | .equi p q => free x y p ∧ free x y q

def matched (x y : T) (u v : Reading T D) :=
  (∀ d, u x d ↔ v y d) ∧ (∀ t, t ≠ x → t ≠ y → ∀ d, u t d ↔ v t d)
def pairs (A : RangeOf T D) (x y : T) :=
  (∀ u, A u → ∃ v, A v ∧ matched x y u v) ∧
  (∀ v, A v → ∃ u, A u ∧ matched x y u v)

theorem invariant (A : RangeOf T D) (x y : T) (h : pairs A x y)
    (c : Context T) (hc : free x y c) (u v : Reading T D)
    (hm : matched x y u v) (ρ : Nat → D) :
    eval A x c u ρ ↔ eval A y c v ρ := by
  induction c generalizing u v ρ with
  | hole i => exact hm.1 _
  | fixed t i => exact hm.2 t hc.1 hc.2 _
  | neg p ih => exact not_congr (ih hc u v hm ρ)
  | both p q ih jh => exact and_congr (ih hc.1 u v hm ρ) (jh hc.2 u v hm ρ)
  | equi p q ih jh => exact iff_congr (ih hc.1 u v hm ρ) (jh hc.2 u v hm ρ)
  | all i p ih => exact forall_congr' (fun d => ih hc u v hm (put ρ i d))
  | must p ih =>
    constructor
    · intro l w hw
      obtain ⟨r,hr,e⟩ := h.2 w hw
      exact (ih hc r w e ρ).mp (l r hr)
    · intro r w hw
      obtain ⟨l,hl,e⟩ := h.1 w hw
      exact (ih hc w l e ρ).mpr (r l hl)

theorem pass (A : RangeOf T D) (x y : T) (v : Reading T D)
    (h : pairs A x y) (eq : Agree v x y) :
    Substitute A v (free x y) x y :=
  fun c hc ρ => invariant A x y h c hc v v ⟨eq, fun _ _ _ _ => Iff.rfl⟩ ρ

def switch (v : World) : World
  | heart => v kidney
  | kidney => v heart
  | t => v t

theorem hearts :
    Substitute definitionOfB actual (free heart kidney) heart kidney ∧
    ¬ Substitute definitionOfB actual (fun _ => True) heart kidney := by
  have h : pairs definitionOfB heart kidney := by
    constructor
    · intro u hu
      refine ⟨switch u,hu,fun _ => Iff.rfl,?_⟩
      intro t a b d
      cases t <;> first | exact Iff.rfl | contradiction
    · intro u hu
      refine ⟨switch u,hu,fun _ => Iff.rfl,?_⟩
      intro t a b d
      cases t <;> first | exact Iff.rfl | contradiction
  exact ⟨pass _ _ _ _ h (fun _ => Iff.rfl), accidental.2.1⟩

def independent : Context Word :=
  .must (.all 0 (.equi (.hole 0) (.both (.fixed man 0) (.neg (.fixed married 0)))))

theorem words (A : RangeOf Word Bool) (h : ∀ u, A u → unpack u)
    (ha : A actual) :
    Substitute A actual (free bachelor U) bachelor U ↔ AnalyticEq A bachelor U := by
  constructor
  · intro swap
    have ok : free bachelor U independent := by simp [free, independent]
    have right : eval A U independent actual (fun _ => true) := by
      simp only [eval,independent,put,ite_true]
      exact h
    have left := (swap independent ok (fun _ => true)).mpr right
    simp only [eval,independent,put,ite_true] at left
    exact fun u hu d => (left u hu d).trans (h u hu d).symm
  · exact fun e c _ ρ => rich_congruence e c ha ρ

theorem split :
    Substitute postulate actual Plain bachelor U ∧
    ¬ Substitute postulate actual (free bachelor U) bachelor U ∧
    Substitute definitionOfB actual (free bachelor U) bachelor U :=
  ⟨(extensional ..).mpr fits.2,
    fun h => weak_rule.2.2.2 ((words postulate (fun _ h => h.1) weak_rule.1).mp h),
    (words definitionOfB (fun _ h => h.1) fits).mpr (fun _ h => h.2)⟩

def oneWay (v : Reading Bool Unit) := v false () → v true ()
def full : Reading Bool Unit := fun _ _ => True

theorem asymmetric :
    Substitute oneWay full (free true false) true false ∧
    ¬ AnalyticEq oneWay true false ∧
    ¬ (∀ v, oneWay v → oneWay (fun i => v (!i))) := by
  let r : Reading Bool Unit := fun i _ => i = true
  have hr : oneWay r := fun _ => rfl
  refine ⟨pass _ _ _ _ ?_ (fun _ => Iff.rfl),
    fun h => Bool.noConfusion ((h r hr ()).mp rfl),
    fun h => Bool.noConfusion (h r hr rfl)⟩
  constructor
  · intro u _
    refine ⟨fun _ => u true, fun h => h, fun _ => Iff.rfl, ?_⟩
    intro i a b
    cases i <;> contradiction
  · intro u _
    refine ⟨fun _ => u false, fun h => h, fun _ => Iff.rfl, ?_⟩
    intro i a b
    cases i <;> contradiction

theorem original :
    ¬ (∀ s t, Stable actual s → Stable actual t → ∀ x y, s x y ↔ t x y) := by
  intro h
  have e := (unique_iff actual).mp h heart kidney (fun _ => Iff.rfl)
  cases e

end Boundary

/-!
## Related arguments

Can responses to possible cases supply the missing distinction between coextension and
synonymy?
-/

namespace Exchange
open Reconstruction
variable {T D : Type}
def retain (u : Reading (Option T) D) : Reading T D := fun t => u (some t)
def install (f : Reading T D → D → Prop) (u : Reading T D) : Reading (Option T) D
  | none => f u
  | some t => u t
def extend (A : RangeOf T D) (f : Reading T D → D → Prop) : RangeOf (Option T) D :=
  fun u => A (retain u) ∧ u none = f (retain u)
def old (A : RangeOf T D) (f : Reading T D → D → Prop) (x : T) : RangeOf T D :=
  fun u => A u ∧ u x = f u
variable (A : RangeOf T D) (f : Reading T D → D → Prop)
theorem expansion (u : Reading T D) :
    A u ↔ ∃ v, extend A f v ∧ retain v = u ∧
      ∀ w, extend A f w → retain w = u → w = v := by
  constructor
  · intro h
    refine ⟨install f u,⟨h,rfl⟩,rfl,?_⟩
    intro w a e
    subst u
    funext t
    cases t with
    | none => exact a.2
    | some _ => rfl
  rintro ⟨v,h,rfl,_⟩
  exact h.1
def lift : Context T → Context (Option T)
  | .hole i => .hole i
  | .fixed t i => .fixed (some t) i
  | .neg p => .neg (lift p)
  | .both p q => .both (lift p) (lift q)
  | .equi p q => .equi (lift p) (lift q)
  | .all i p => .all i (lift p)
  | .must p => .must (lift p)
theorem conserve (t : T) (c : Context T) (u : Reading (Option T) D) (ρ : Nat → D) :
    eval (extend A f) (some t) (lift c) u ρ ↔ eval A t c (retain u) ρ := by
  induction c generalizing u ρ with
  | hole | fixed => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _ _)
  | both _ _ i j => exact and_congr (i _ _) (j _ _)
  | equi _ _ i j => exact iff_congr (i _ _) (j _ _)
  | all _ _ ih => exact forall_congr' (fun _ => ih _ _)
  | must _ ih =>
    constructor
    · intro h v a
      exact (ih (install f v) ρ).mp (h _ ⟨a,rfl⟩)
    · intro h v a
      exact (ih v ρ).mpr (h _ a.1)

theorem old_test (u : Reading T D) (h : A u) (x y : T) :
    Substitute (extend A f) (install f u) (fun _ => True) (some x) (some y) ↔
    Substitute A u (fun _ => True) x y := by
  rw [rich (show extend A f (install f u) from ⟨h,rfl⟩),rich h]
  exact ⟨fun eq v a => eq (install f v) ⟨a,rfl⟩,fun eq v a => eq (retain v) a.1⟩
theorem restriction (t : T) :
    old A f t = A ↔ ∀ u, A u → u t = f u := by
  constructor
  · intro e u a
    have h : old A f t u := by rw [e]; exact a
    exact h.2
  intro h
  funext u
  exact propext ⟨fun a => a.1,fun a => ⟨a,h u a⟩⟩

theorem abbreviation (u : Reading T D) (h : A u) (x : T) :
    Substitute (extend A (fun v => v x)) (install (fun v => v x) u)
      (fun _ => True) none (some x) := by
  apply (rich (show extend A (fun v => v x) (install (fun v => v x) u) from ⟨h,rfl⟩) _ _).mpr
  intro v g d
  exact Iff.of_eq (congrFun g.2 d)

inductive Scene where
  | horse | unicorn | other
open Scene
def answer (broad : Bool) : Scene → Bool
  | horse => true
  | unicorn => broad
  | other => false
def fit (pic : Scene → Prop) (reply : Option Bool) (b : Bool) :=
  ∃ c, pic c ∧ (∀ r, reply = some r → answer b c = r)
def result (b : Bool) (c : Scene) : Reading Bool Unit :=
  fun t _ => answer (t && b) c = true
def models (ok : Bool → Prop) : RangeOf Bool Unit :=
  fun u => ∃ b c, ok b ∧ u = result b c
def actual := result false horse
theorem live (ok : Bool → Prop) (h : ∃ b, ok b) : models ok actual := by
  obtain ⟨b,a⟩ := h
  exact ⟨b,horse,a,rfl⟩
theorem tested (ok : Bool → Prop) (h : ∃ b, ok b) :
    Substitute (models ok) actual Plain true false ∧
    (Substitute (models ok) actual (fun _ => True) true false ↔ ¬ok true) := by
  refine ⟨(extensional ..).mpr (fun _ => Iff.rfl),?_⟩
  rw [rich (live _ h)]
  constructor
  · intro eq b
    cases (show false = true from (eq _ ⟨true,unicorn,b,rfl⟩ ()).mp rfl)
  · rintro no _ ⟨(_|_),c,a,rfl⟩ d
    · exact Iff.rfl
    exact False.elim (no a)
theorem imposed :
    let all := models (fun _ => True)
    let fixed := old all (fun v => v false) true
    fixed actual ∧ fixed ≠ all ∧
    Substitute fixed actual (fun _ => True) true false ∧
    ¬ Substitute all actual (fun _ => True) true false := by
  intro all fixed
  have h : fixed actual := ⟨live _ ⟨true,trivial⟩,rfl⟩
  have bad : ¬ Substitute all actual (fun _ => True) true false :=
    fun y => (tested (fun _ => True) ⟨true,trivial⟩).2.mp y trivial
  have yes : Substitute fixed actual (fun _ => True) true false :=
    (rich h _ _).mpr (fun _ a d => Iff.of_eq (congrFun a.2 d))
  exact ⟨h,fun eq => bad (eq ▸ yes),yes,bad⟩
def exactPic (c : Scene) := c = unicorn
def horsePic (c : Scene) := c = unicorn ∨ c = horse
def doubtful (c : Scene) := c = unicorn ∨ c = other
theorem caption (p : Scene → Prop) (r : Bool) (b : Bool) :
    fit p (some r) b ↔
      (p unicorn ∧ b = r) ∨ (p horse ∧ true = r) ∨ (p other ∧ false = r) := by
  constructor
  · rintro ⟨(_|_|_),h,f⟩
    · exact .inr (.inl ⟨h,f _ rfl⟩)
    · exact .inl ⟨h,f _ rfl⟩
    exact .inr (.inr ⟨h,f _ rfl⟩)
  rintro (⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩)
  · exact ⟨unicorn,a,fun _ h => Option.some.inj h⟩
  · exact ⟨horse,a,fun _ h => Option.some.inj h⟩
  exact ⟨other,a,fun _ h => Option.some.inj h⟩

theorem classification (p : Scene → Prop) (r : Bool) (intended : p unicorn) :
    Substitute (models (fit p (some r))) actual (fun _ => True) true false ↔
      r = false ∧ ¬p other := by
  have h : ∃ b, fit p (some r) b := ⟨r,(caption ..).mpr (.inl ⟨intended,rfl⟩)⟩
  rw [(tested _ h).2,caption]
  cases r <;> simp [intended]

theorem control :
    (∀ b, fit horsePic (some true) b ∧ fit doubtful (some false) b ∧ fit exactPic none b) ∧
    (∀ b r, fit exactPic (some r) b ↔ b = r) ∧
    Substitute (models (fit horsePic (some false))) actual (fun _ => True) true false ∧
    ¬Substitute (models (fit doubtful (some false))) actual (fun _ => True) true false ∧
    ¬Substitute (models (fit exactPic none)) actual (fun _ => True) true false := by
  have silence : ∀ b, fit exactPic none b := fun _ => ⟨unicorn,rfl,fun _ h => by cases h⟩
  refine ⟨fun b => ⟨?_,?_,silence b⟩,?_,?_,?_,?_⟩
  · exact (caption ..).mpr (.inr (.inl ⟨.inr rfl,rfl⟩))
  · exact (caption ..).mpr (.inr (.inr ⟨.inr rfl,rfl⟩))
  · intro b r; simp [caption,exactPic]
  · exact (classification _ _ (.inl rfl)).mpr ⟨rfl,by simp [horsePic]⟩
  · exact fun h => ((classification _ _ (.inl rfl)).mp h).2 (.inr rfl)
  exact fun h => (tested _ ⟨true,silence true⟩).2.mp h (silence true)
def exotic (c : Scene) : Reading Bool Unit :=
  fun t _ => c = horse ∨ (t = true ∧ c = other)
def expanded : RangeOf Bool Unit :=
  fun v => models (fit exactPic (some false)) v ∨ ∃ c, v = exotic c
theorem further_rival :
    Agree (exotic horse) true false ∧
    (∀ t, ¬exotic unicorn t ()) ∧
    Substitute (models (fit exactPic (some false))) actual (fun _ => True) true false ∧
    ¬ Substitute expanded actual (fun _ => True) true false := by
  have h : expanded actual :=
    .inl (live _ ⟨false,(caption ..).mpr (.inl ⟨rfl,rfl⟩)⟩)
  refine ⟨fun _ => ⟨fun _ => .inl rfl,fun _ => .inl rfl⟩,?_,?_,?_⟩
  · simp [exotic]
  · exact (classification exactPic _ rfl).mpr ⟨rfl,by simp [exactPic]⟩
  intro s
  have bad := ((rich h _ _).mp s _ (.inr ⟨other,rfl⟩) ()).mp (.inr ⟨rfl,rfl⟩)
  simp [exotic] at bad
end Exchange

end Philosophy.Arguments.Analyticity
end
