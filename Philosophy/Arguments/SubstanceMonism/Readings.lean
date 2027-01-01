module

public import Philosophy.Arguments.SubstanceMonism.Reconstruction

/-!
# Spinoza — Substance monism

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SubstanceMonism

/-!
## Alternative premises

Can maximality replace possession of every attribute?
-/

namespace Alternatives
open Reconstruction
variable {W S A : Type}
abbrev Family (A : Type) := (A → Prop) → Prop
def Maximal (ok : Family A) (u : A → Prop) : Prop :=
  ok u ∧ ∀ v, ok v → (∀ a, u a → v a) → ∀ a, v a → u a

def oneBlock : Family (Bool × Nat) := fun u => ∃ b, ∀ a, u a → b = a.1
theorem split : (∀ b, Maximal oneBlock (blocks.has b) ∧ Many blocks b) ∧
    ¬ ∃ g, OnlyAt blocks g () := by
  refine ⟨fun b => ⟨⟨⟨b,fun _ h => h⟩,?_⟩,infinite_blocks.1 b⟩,?_⟩
  · rintro v ⟨c, hc⟩ le a ha
    have eq : c = b := hc (b,0) (le (b,0) rfl)
    exact eq.symm.trans (hc a ha)
  · rintro ⟨g,h⟩
    exact Bool.false_ne_true ((h.2 false trivial).trans (h.2 true trivial).symm)

def extensible (m : Account W S A) (ok : Family A) (g : S) :=
  ∀ w x, m.sub w x → ∃ a, m.has x a ∧ ok (fun z => m.has g z ∨ z = a)

theorem test {m : Account W S A} {g : S} {ok : Family A}
    (mx : Maximal ok (m.has g)) (p5 : P5 m) (e : Expressed m) (n : Necessary m g) :
    extensible m ok g ↔ ∀ w, OnlyAt m g w := by
  constructor
  · intro h w
    refine (overlap_iff p5 e w (n w)).mpr ?_
    intro x hx
    obtain ⟨a,ha,add⟩ := h w x hx
    exact ⟨a,ha,mx.2 _ add (fun _ hh => Or.inl hh) a (Or.inr rfl)⟩
  · intro h w x hx
    obtain ⟨a,ha⟩ := e w x hx
    have hg : m.has g a := (h w).2 x hx ▸ ha
    refine ⟨a,ha,?_⟩
    have eq : (fun z => m.has g z ∨ z = a) = m.has g := by
      funext z
      exact propext ⟨fun t => t.elim id (fun hh => hh.symm ▸ hg),Or.inl⟩
    rw [eq]
    exact mx.1

theorem conceived {m : Account W S A} {g : S} {ok : Family A}
    (mx : Maximal ok (m.has g)) (p5 : P5 m) (e : Expressed m) (n : Necessary m g)
    (x : extensible m ok g) (real : Realizable m) (w : W) : P14 m g w := by
  have u := (test mx p5 e n).mp x
  refine ⟨u w,fun y h => ?_⟩
  obtain ⟨v,hv⟩ := real y h
  exact (u v).2 y hv

def spare : Account Unit Unit Bool := ⟨fun _ _ => True, fun _ a => a = true, fun _ => True⟩
theorem unused : Maximal (fun u => ∀ b, u b → b = true) (spare.has ()) ∧
    extensible spare (fun u => ∀ b, u b → b = true) () ∧
    ¬ Absolute spare () ∧ P14 spare () () := by
  refine ⟨⟨fun _ h => h, fun _ h _ => h⟩,fun _ _ _ => ⟨true,rfl,?_⟩,
    fun h => Bool.false_ne_true (h false),⟨⟨trivial,fun _ _ => rfl⟩,fun _ _ => rfl⟩⟩
  exact fun _ h => h.elim id id
end Alternatives

/-!
## Boundary case

Can nonsharing exclude a conceived rival that never coexists with God?
-/

namespace Boundary
open Reconstruction
variable {W S A : Type} (m : Account W S A)

def Across := ∀ w v x y, m.sub w x → m.sub v y → Shares m x y → x = y

def Joint := ∀ w v x y, m.sub w x → m.sub v y → Shares m x y →
  ∃ u, m.sub u x ∧ m.sub u y

theorem scope : Across m ↔ P5 m ∧ Joint m := by
  constructor
  · intro h
    refine ⟨fun w => h w w,?_⟩
    intro w v x y hx hy s
    obtain rfl := h w v x y hx hy s
    exact ⟨w,hx,hx⟩
  · rintro ⟨p,j⟩ w v x y hx hy s
    obtain ⟨u,a,b⟩ := j w v x y hx hy s
    exact p u x y a b s

theorem alternating :
    P5 alternation ∧ ¬ Joint alternation ∧ ¬ P14 alternation false false := by
  obtain ⟨_,_,p,_,_,_,bad⟩ := merely_actual
  exact ⟨p,fun j => Bool.false_ne_true ((scope _).mpr ⟨p,j⟩ false true false true
    rfl rfl ⟨0,True.intro,True.intro⟩),bad⟩

theorem revised (g : S) (actual : W) (here : m.sub actual g) (full : Absolute m g)
    (express : Expressed m) (cross : Across m) (real : Realizable m) :
    P14 m g actual ∧ (Necessary m g ↔ ∀ w, ∃ x, m.sub w x) := by
  have only : ∀ w x, m.sub w x → x = g := by
    intro w x hx
    obtain ⟨a,h⟩ := express w x hx
    exact cross w actual x g hx here ⟨a,h,full a⟩
  refine ⟨⟨⟨here,only actual⟩,?_⟩,fun h w => ⟨g,h w⟩,?_⟩
  · intro x hx
    obtain ⟨w,h⟩ := real x hx
    exact only w x h
  · intro occupied w
    obtain ⟨x,h⟩ := occupied w
    exact (only w x h) ▸ h

def vacant : Account Bool Unit Nat := ⟨fun w _ => w = true, fun _ _ => True, fun _ => True⟩

theorem vacancy : Across vacant ∧ Realizable vacant ∧ P14 vacant () true ∧
    ¬ Necessary vacant () := by
  have c : Across vacant := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
  have r : Realizable vacant := fun _ _ => ⟨true,rfl⟩
  exact ⟨c,r,(revised vacant () true rfl (fun _ => True.intro)
    (fun _ _ _ => ⟨0,True.intro⟩) c r).1,fun h => Bool.false_ne_true (h false)⟩

theorem seventh (p : P5 m)
    (persist : ∀ w x, m.sub w x → Necessary m x) : Across m :=
  fun w v x y hx hy shared => p w x y hx (persist v y hy w) shared

theorem positive : Across single ∧ Necessary single false ∧ P14 single false false := by
  obtain ⟨n,_,_,_,p,_,_,h⟩ := compatible
  exact ⟨seventh single p (fun _ _ hx _ => hx),n,h false⟩
end Boundary

/-!
## Related arguments

Can a true idea of substance be satisfied by something other than its purported subject?
-/

namespace Exchange

open Reconstruction
variable {W S A : Type} (m : Account W S A)
def independent (via : S → S → Prop) (x : S) :=
  via x x ∧ ∀ y, via x y → x = y
def accepts (truth : S → Prop) (via : S → S → Prop) :=
  ∀ x, m.conceived x → truth x ∧ independent via x

def ground (truth : S → Prop) (via matchBy : S → S → Prop) :=
  ∀ x, truth x → (∃ y, y ≠ x ∧ via x y) ∨
    ∃ w y, m.sub w y ∧ matchBy x y

variable {m} {truth : S → Prop} {via matchBy : S → S → Prop}

theorem answer (t : ground m truth via matchBy)
    (scope : accepts m truth via) :
    ∀ x, m.conceived x → ∃ w y, m.sub w y ∧ matchBy x y := by
  intro x h
  obtain ⟨u,_,a⟩ := scope x h
  exact (t x u).resolve_left (fun ⟨y,n,v⟩ => n (a _ v).symm)

theorem bearer (t : ground m truth via Eq) (scope : accepts m truth via) :
    Realizable m := by
  intro x h
  obtain ⟨w,y,b,rfl⟩ := answer t scope x h
  exact ⟨w,b⟩

theorem actual_return (g : S) (here : W)
    (p : P5 m) (a : Expressed m) (full : Absolute m g) (god : Necessary m g)
    (t : ground m truth via Eq) (scope : accepts m truth via) :
    P14 m g here := proposition14 p a full god (bearer t scope) here

theorem weaker (g : S) (p : P5 m) (a : Expressed m)
    (full : Absolute m g) (god : Necessary m g)
    (t : ground m truth via (SameProfile m)) (scope : accepts m truth via) :
    ∀ x, m.conceived x → SameProfile m x g := by
  intro x h
  obtain ⟨w,y,b,s⟩ := answer t scope x h
  exact (only_granted p a full w (god w)).2 _ b ▸ s

theorem proxy :
    let all := fun _ : Bool => True
    accepts imagined all Eq ∧ ground imagined all Eq (SameProfile imagined) ∧
    (∀ x, imagined.conceived x → SameProfile imagined x false) ∧
    Independence imagined Eq ∧ ProfileIdentity imagined ∧
    OnlyAt imagined false false ∧ ¬ Realizable imagined ∧
    ¬ground imagined all Eq Eq ∧ ¬P14 imagined false false := by
  obtain ⟨n,f,a,p,o,r,t⟩ := conceived_only
  have good : accepts imagined (fun _ => True) Eq := fun _ _ => ⟨trivial,rfl,fun _ h => h⟩
  have fit : ground imagined (fun _ => True) Eq (SameProfile imagined) :=
    fun _ _ => .inr ⟨false,false,rfl,fun _ => Iff.rfl⟩
  exact ⟨good,fit,weaker false p a f n fit good,fun _ _ _ => ⟨rfl,fun _ h => h⟩,
    ((strength_of_five a).mp p).1,o false,r,fun u => r (bearer u good),t⟩

/- False names God. True names a distinct thought target. -/
def narrow (x : Bool) := x = false
def dependence (x y : Bool) := x = y ∨ (x = true ∧ y = false)

theorem exclusions :
    let all := fun _ : Bool => True
    (ground imagined narrow Eq Eq ∧ independent Eq true ∧
      ¬narrow true ∧ ¬ accepts imagined narrow Eq) ∧
    (ground imagined all dependence Eq ∧ all true ∧
      ¬independent dependence true ∧ ¬ accepts imagined all dependence) ∧
    ¬Realizable imagined ∧
    accepts single narrow Eq ∧ ground single narrow Eq Eq ∧ P14 single false false := by
  have t : ground imagined narrow Eq Eq :=
    fun _ e => .inr ⟨false,_,rfl,e⟩
  have v : ground imagined (fun _ => True) dependence Eq := by
    rintro (_|_) _
    · exact .inr ⟨false,false,rfl,rfl⟩
    · exact .inl ⟨false,Bool.false_ne_true,.inr ⟨rfl,rfl⟩⟩
  have bad : ¬independent dependence true :=
    fun h => Bool.false_ne_true (h.2 false (.inr ⟨rfl,rfl⟩)).symm
  obtain ⟨n,a,_,e,p,_⟩ := compatible
  have h : accepts single narrow Eq := fun _ u => ⟨u,rfl,fun _ k => k⟩
  exact ⟨⟨t,⟨rfl,fun _ k => k⟩,fun k => Bool.false_ne_true k.symm,
    fun s => conceived_only.2.2.2.2.2.1 (bearer t s)⟩,
    ⟨v,trivial,bad,fun s => bad (s true trivial).2⟩,
    conceived_only.2.2.2.2.2.1,h,t,actual_return false false p e a n t h⟩

def demands (s : Account W S A) (x y : S) :=
  ∀ a, s.has x a → s.has y a

theorem affirmative {g : S} (full : Absolute m g) (x : S)
    (D : S → Prop) (pos : ∀ y, demands m x y → D y) :
    D g ∧ ¬ (∀ y, D y → y ≠ g) := by
  have d := pos g (fun a _ => full a)
  exact ⟨d,fun excludes => excludes g d rfl⟩

def partialClaim : Account Unit Bool Bool where
  sub _ x := x = false
  has x a := x = false ∨ a = false
  conceived _ := True

theorem negative :
    let m := partialClaim
    Absolute m false ∧ P5 m ∧ Necessary m false ∧ Expressed m ∧
    ground m (fun _ => True) Eq (demands m) ∧
    ¬ground m (fun _ => True) Eq (SameProfile m) ∧
    (m.has true false ∧ ¬m.has true true) ∧
    ¬ (m.has false false ∧ ¬m.has false true) ∧
    ¬P14 m false () := by
  have u : Absolute partialClaim false := fun _ => .inl rfl
  have t : accepts partialClaim (fun _ => True) Eq :=
    fun _ _ => ⟨trivial,rfl,fun _ h => h⟩
  have p : P5 partialClaim := fun _ _ _ a b _ => a.trans b.symm
  have s : Expressed partialClaim := fun _ _ _ => ⟨false,.inr rfl⟩
  have n : Necessary partialClaim false := fun _ => rfl
  have no : ¬partialClaim.has true true := by simp [partialClaim]
  exact ⟨u,p,n,s,fun _ _ => .inr ⟨(),false,rfl,fun a _ => u a⟩,
    fun h => no ((weaker false p s u n h t true trivial true).mpr (u true)),
    ⟨.inr rfl,no⟩,fun h => h.2 (u true),fun h => Bool.false_ne_true (h.2 true trivial).symm⟩

theorem all_indices (t : ground m truth via Eq) (scope : accepts m truth via)
    (involves absent : S → Prop)
    (nature : ∀ w x, m.sub w x → involves x)
    (ax : ∀ x, absent x → ¬involves x)
    (denial : ∀ x, m.conceived x → ∀ w, ¬m.sub w x → absent x) :
    ∀ x, m.conceived x → Necessary m x := by
  intro x h
  obtain ⟨w,b⟩ := bearer t scope _ h
  exact first_proof involves absent (nature _ _ b) ax (denial x h)

theorem no_shortcut :
    let all := fun _ : Bool => True
    let absent := fun _ : Bool => False
    (∀ x, absent x → ¬all x) ∧
    ground alternation all Eq Eq ∧ accepts alternation all Eq ∧
    (∀ w x, alternation.sub w x → all x) ∧
    ¬(∀ x, alternation.conceived x → ∀ w, ¬alternation.sub w x → absent x) ∧
    ¬Necessary alternation false ∧ ¬P14 alternation false false := by
  obtain ⟨_,_,_,_,_,n,f⟩ := merely_actual
  exact ⟨fun _ h => h.elim,fun x _ => .inr ⟨x,x,rfl,rfl⟩,
    fun _ _ => ⟨trivial,rfl,fun _ h => h⟩, fun _ _ _ => trivial,
    fun k => k false trivial true Bool.false_ne_true,n,f⟩

theorem exact_cost (scope : accepts m truth via)
    (coverage : ∀ x, truth x → independent via x → m.conceived x)
    (reflexive : ∀ x, truth x → via x x) :
    ground m truth via Eq ↔ Realizable m := by
  refine ⟨fun h => bearer h scope,?_⟩
  intro real x hx
  by_cases d : ∃ y, y ≠ x ∧ via x y
  · exact .inl d
  · have i : independent via x := ⟨reflexive _ hx,fun y h =>
      Classical.byContradiction fun n => d ⟨y,Ne.symm n,h⟩⟩
    obtain ⟨w,r⟩ := real x (coverage x hx i)
    exact .inr ⟨w,x,r,rfl⟩

theorem still_need_all :
    accepts blocks (fun _ => True) Eq ∧
    ground blocks (fun _ => True) Eq Eq ∧
    (∀ x, Many blocks x ∧ Necessary blocks x) ∧
    blocks.has true (true,0) ∧ ¬ blocks.has false (true,0) ∧
    ¬P14 blocks false () := by
  obtain ⟨many,_,_,_,_,_,_,n,_,none⟩ := infinite_blocks
  exact ⟨fun _ _ => ⟨trivial,rfl,fun _ h => h⟩,
    fun x _ => .inr ⟨(),x,trivial,rfl⟩,
    fun x => ⟨many x,n x⟩,rfl,Bool.false_ne_true,fun h => none ⟨false,h.1⟩⟩

end Exchange

end Philosophy.Arguments.SubstanceMonism
end
