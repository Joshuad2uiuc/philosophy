module

public import Philosophy.Arguments.Inscrutability.Reconstruction

/-!
# Quine — Inscrutability of reference

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Inscrutability

/-!
## Alternative premises

Can two gesture reports agree separately but conflict as a pair?
-/

namespace Alternatives
open Reconstruction
variable {D E : Type}
def add (m : Manual E) (r : E → E → Prop) : Manual E :=
  { m with relation := fun n => match n with
    | 0 => r
    | k+1 => m.relation k }

def descends (g : E → D) (m : Manual D) (n : Manual E) (r : E → E → Prop) :=
  ∃ t, Agrees g (add m t) (add n r)

theorem extension (g : E → D) (cov : Covers g) (m : Manual D) (n : Manual E)
    (h : Agrees g m n) (r : E → E → Prop) :
    descends g m n r ↔
      ∀ a b c d, g a = g c → g b = g d → (r a b ↔ r c d) := by
  constructor
  · rintro ⟨t,H⟩ a b c d ac bd
    have f : ∀ x y, r x y ↔ t (g x) (g y) :=
      ((agreement_iff g cov _ _).mp H).2.1 0
    rw [f a b,f c d,ac,bd]
  · intro k
    obtain ⟨u,v,w⟩ := (agreement_iff g cov _ _).mp h
    refine ⟨fun x y => ∃ a b, g a = x ∧ g b = y ∧ r a b,
      (agreement_iff g cov _ _).mpr ⟨u,?_,w⟩⟩
    rintro (_|p) x y
    · refine ⟨fun e => ⟨x,y,rfl,rfl,e⟩,?_⟩
      rintro ⟨a,b,i,j,l⟩
      exact (k a b x y i j).mp l
    · exact v p x y

theorem marginals_fail :
    (∀ x : Part, (∃ y, x = y) ∧ (∃ y, y = x)) ∧
    ¬ descends owner rabbit groupedParts Eq := by
  refine ⟨fun x => ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩,fun h => ?_⟩
  have e := ((extension owner (fun _ => ⟨.ear,rfl⟩) _ _ rabbit_test.1 Eq).mp h
    .ear .ear .ear .tail rfl rfl).mp rfl
  contradiction

theorem coordinated : descends owner rabbit groupedParts belongs :=
  (extension owner (fun _ => ⟨.ear,rfl⟩) _ _ rabbit_test.1 belongs).mpr
    (fun _ _ _ _ _ _ => ⟨fun _ => rfl,fun _ => rfl⟩)
end Alternatives

/-!
## Boundary case

Do locally equivalent manuals agree when we identify an animal again?
-/

namespace Boundary
open Reconstruction
variable {D E : Type}

def localFit (g : E → D) := Uniform g (fun x y => g x = g y)

def carries (g h : E → D) (part : E → E) (whole : D → D) :=
  ∀ x, h (part x) = whole (g x)

def reports (g h : E → D) (part : E → E) (whole : D → D) :=
  ∀ x (p : D → Prop), p (h (part x)) ↔ p (whole (g x))

theorem report_criterion (g h : E → D) (part : E → E) (whole : D → D) :
    reports g h part whole ↔ carries g h part whole := by
  refine ⟨fun a x => (a x (· = whole (g x))).mpr rfl,?_⟩
  intro a x p
  rw [a x]

theorem lift_criterion (g h : E → D) (part : E → E) (cov : Covers g) :
    (∃ whole, carries g h part whole) ↔
    ∀ x y, g x = g y → h (part x) = h (part y) := by
  constructor
  · rintro ⟨w,f⟩ x y e
    rw [f x,f y,e]
  · intro ok
    refine ⟨fun d => h (part (Classical.choose (cov d))),?_⟩
    exact fun x => ok _ _ (Classical.choose_spec (cov (g x))).symm

abbrev Part := Bool × Bool
def initial (x : Part) := x.1
def switched (x : Part) := !x.1
def divided (x : Part) := x.2
theorem local_all : localFit initial ∧ localFit switched ∧ localFit divided := by
  have f : ∀ g : Part → Bool, Covers g → localFit g :=
    fun g c => (uniform_iff (false,false) g _).mpr ⟨c,fun _ _ => Iff.rfl⟩
  exact ⟨f _ (fun d => ⟨(d,false),rfl⟩),f _ (fun d => ⟨(!d,false),Bool.not_not _⟩),
    f _ (fun d => ⟨(false,d),rfl⟩)⟩

theorem return_test :
    ¬ reports initial switched id id ∧ reports initial switched id Bool.not ∧
    ¬ ∃ f, carries initial divided id f := by
  refine ⟨fun a => Bool.noConfusion ((report_criterion _ _ _ _).mp a (false,false)),
    (report_criterion _ _ _ _).mpr (fun _ => rfl),?_⟩
  rintro ⟨f,h⟩
  exact Bool.noConfusion ((h (false,false)).trans (h (false,true)).symm)

theorem later_agreement (g h : E → D) (part : E → E) (whole : D → D)
    (link : carries g h part whole) (old : Manual D) (later : Manual E)
    (agree : Agrees h old later) (ρ : Assignment E) (p : Formula) :
    eval later (part ∘ ρ) p ↔ eval old (whole ∘ g ∘ ρ) p := by
  have e : h ∘ part ∘ ρ = whole ∘ g ∘ ρ := funext (fun i => link (ρ i))
  rw [agree,e]

theorem limited_reports :
    (∀ x (p : Bool → Prop), (p true ↔ p false) →
      (p (switched x) ↔ p (initial x))) ∧ ¬ carries initial switched id id := by
  refine ⟨?_,fun h => return_test.1 ((report_criterion _ _ _ _).mpr h)⟩
  rintro ⟨b,_⟩ p hp
  cases b
  · exact hp
  · exact hp.symm

def rotate : Option Bool → Option Bool
  | none => none
  | some x => some (!x)

theorem one_anchor :
    localFit rotate ∧ rotate none = none ∧ ¬ carries id rotate id id ∧
    carries id rotate id rotate := by
  refine ⟨(uniform_iff none rotate _).mpr ⟨?_,fun _ _ => Iff.rfl⟩,rfl,?_,fun _ => rfl⟩
  · rintro (_|b)
    · exact ⟨none,rfl⟩
    · exact ⟨some (!b),congrArg some (Bool.not_not _)⟩
  · intro h
    have e : some true = some false := h (some false)
    cases e

theorem reversible :
    (∀ x : Part, x.swap.swap = x) ∧ carries initial divided Prod.swap id :=
  ⟨fun _ => rfl,fun _ => rfl⟩
end Boundary

/-!
## Related arguments

Does an ear and tail counting as one rabbit preserve ordinary judgments about a white ear?
-/

namespace Exchange
open Reconstruction
variable {E : Type}
def simple (n w : E → Prop) := ∃ x, n x ∧ w x
theorem leak (e r w : E → Prop) (incl : ∀ x, e x → r x) :
    simple e w → simple r w := by
  rintro ⟨x,a,b⟩
  exact ⟨x,incl x a,b⟩

def color (c : E → E → Prop) (w : E → Prop) (x : E) :=
  ∀ y, c x y → w y
def nominal (c : E → E → Prop) (n : E → Prop) (x : E) :=
  n x ∧ ∀ y, c x y ↔ n y
def compound (c : E → E → Prop) (n w : E → Prop) :=
  simple (nominal c n) (color c w)
def white (n w : E → Prop) := ∀ y, n y → w y
theorem shape (c : E → E → Prop) (n w : E → Prop) :
    compound c n w ↔ (∃ x, nominal c n x) ∧ white n w := by
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨⟨x,h⟩,fun y e => k y ((h.2 y).mpr e)⟩
  · rintro ⟨⟨x,h⟩,k⟩
    exact ⟨x,h,fun y e => k y ((h.2 y).mp e)⟩
def whole (_ : Part) : Prop := True
def ear (x : Part) := x = .ear
theorem leak_again :
    simple whole (color Eq ear) ∧ ¬simple whole (color belongs ear) ∧
    simple ear (color Eq ear) ∧ ¬white whole ear := by
  refine ⟨⟨.ear,trivial,?_⟩,?_,⟨.ear,rfl,?_⟩,?_⟩
  · rintro _ rfl; rfl
  · rintro ⟨_,_,h⟩; cases h .tail rfl
  · rintro _ rfl; rfl
  · intro h; cases h .tail trivial

theorem outcomes (w : Part → Prop) :
    (compound belongs whole w ↔ white whole w) ∧
    (compound Eq ear w ↔ white ear w) ∧
    ¬compound Eq whole w ∧ ¬compound belongs ear w := by
  simp only [shape]
  refine ⟨and_iff_right ⟨.ear,trivial,fun _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩,
    and_iff_right ⟨.ear,rfl,fun _ => eq_comm⟩,?_,?_⟩
  · rintro ⟨⟨x,_,c⟩,_⟩
    cases ((c .ear).mpr trivial).symm.trans ((c .tail).mpr trivial)
  · rintro ⟨⟨_,_,c⟩,_⟩
    cases (c .tail).mp rfl

theorem shared (c : E → E → Prop) (r e : E → Prop) (x : E)
    (rx : nominal c r x) (ex : nominal c e x) : r = e :=
  funext fun y => propext (((rx.2 y).symm).trans (ex.2 y))

theorem shift_context :
    (∀ c, ¬∃ x, nominal c whole x ∧ nominal c ear x) ∧
    (∃ x, nominal belongs whole x ∧ nominal Eq ear x) ∧
    (∃ x y, nominal belongs whole x ∧ nominal Eq ear y ∧ belongs x y ∧ color Eq ear y) := by
  have r : ∀ x, nominal belongs whole x :=
    fun _ => ⟨trivial,fun _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩
  have e : nominal Eq ear .ear := ⟨rfl,fun _ => eq_comm⟩
  refine ⟨?_,⟨.ear,r _,e⟩,⟨.tail,.ear,r _,e,rfl,?_⟩⟩
  · rintro c ⟨x,a,b⟩
    have bad : ear .tail := shared c whole ear x a b ▸ (show whole .tail from trivial)
    cases bad
  · rintro _ rfl; rfl

def old (w : Part → Prop) : Manual Bool :=
  ⟨fun p b => match p with
   | 0 => b = false
   | 1 => b = true
   | _ => if b then white ear w else white whole w,
   fun _ x y => x = false ∧ y = true, Eq⟩
def tag (x : Option Part) : Bool := x.isNone
def linked (x y : Option Part) := tag x = tag y
def marked (w : Part → Prop) := reinterpret tag (old w) linked
theorem transfer (w : Part → Prop) : Agrees tag (old w) (marked w) := by
  have c : Covers tag := by
    intro t
    cases t
    · exact ⟨some .ear,rfl⟩
    · exact ⟨none,rfl⟩
  exact transport _ c _ _ ⟨fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
def sample (x : Option Part) := x.getD .ear
def view (x : Option Part) : Part → Part → Prop :=
  if tag x then Eq else belongs
theorem reads (x : Option Part) (w : Part → Prop) :
    ((marked w).kind 0 x ↔ nominal (view x) whole (sample x)) ∧
    ((marked w).kind 1 x ↔ nominal (view x) ear (sample x)) ∧
    ((marked w).kind 2 x ↔ color (view x) w (sample x)) := by
  cases x with
  | none =>
    exact ⟨⟨(fun h => by cases h),fun h => by cases (h.2 .tail).mpr trivial⟩,
     ⟨fun _ => ⟨rfl,fun _ => eq_comm⟩,fun _ => rfl⟩,
     ⟨fun h y e => h y (Eq.symm e),fun h y e => h y (Eq.symm e)⟩⟩
  | some i =>
    exact ⟨⟨fun _ => ⟨trivial,fun _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩,fun _ => rfl⟩,
      ⟨(fun h => by cases h),fun h => by cases (h.2 .tail).mp rfl⟩,
      ⟨fun h y _ => h y trivial,fun h y _ => h y rfl⟩⟩

def rho : Assignment (Option Part) := some ∘ gestures
def whiteSome (p : Nat) : Formula := .someOne (.both (.kind p 0) (.kind 2 0))
theorem retest :
    eval (marked ear) rho question ∧ ¬eval (marked ear) rho two ∧
    eval (marked ear) rho (whiteSome 1) ∧ ¬eval (marked ear) rho (whiteSome 0) ∧
    ¬eval (marked ear) rho (.someOne (.both (.kind 0 0) (.kind 1 0))) ∧
    eval (marked ear) rho (.both (.someOne (.kind 0 0)) (.someOne (.kind 1 0))) := by
  refine ⟨rfl,?_,⟨none,rfl,fun _ => id⟩,?_,?_,⟨⟨some .tail,rfl⟩,⟨none,rfl⟩⟩⟩
  · rintro ⟨f,h,sep⟩
    have a : tag (f 0) = false := h 0
    have b : tag (f 1) = false := h 1
    exact (by decide : (0:Fin 2) ≠ 1) (sep 0 1 (a.trans b.symm))
  · rintro ⟨(_|i),a,b⟩
    · cases a
    exact leak_again.2.2.2 b
  · rintro ⟨x,a,b⟩
    have bad := (show tag x = false from a).symm.trans (show tag x = true from b)
    contradiction
theorem no_global (c : Part → Part → Prop) (allowed : c = Eq ∨ c = belongs) :
    ¬ ((∃ x, nominal c whole x) ∧ (∃ y, nominal c ear y)) := by
  rintro ⟨⟨x,_,r⟩,⟨_,_,e⟩⟩
  rcases allowed with rfl|rfl
  · cases ((r .ear).mpr trivial).symm.trans ((r .tail).mpr trivial)
  · cases (e .tail).mp rfl
end Exchange

end Philosophy.Arguments.Inscrutability
end
