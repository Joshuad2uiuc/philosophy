module

public import Std

/-!
# Aquinas — The Second Way

If removing a cause disables its effect, must every active chain of causes have a first member?
-/

@[expose] public section
namespace Philosophy.Arguments.SecondWay

namespace Reconstruction

variable {N : Type}

-- R a b says b requires a as an efficient cause in this order.
inductive Route (R : N → N → Prop) : N → N → Prop where
  | same (a : N) : Route R a a
  | step {a b c : N} : R a b → Route R b c → Route R a c

variable {R : N → N → Prop} {a b c : N}

theorem join_routes (ab : Route R a b) (bc : Route R b c) : Route R a c := by
  induction ab with
  | same => exact bc
  | step h _ ih => exact .step h (ih bc)

def Source (R : N → N → Prop) (a : N) := ∀ z, ¬R z a
def Productive (R : N → N → Prop) (a : N) := ∃ b, R a b
def First (R : N → N → Prop) (a : N) := Source R a ∧ Productive R a
def Acyclic (R : N → N → Prop) := ∀ x y, R x y → ¬Route R y x

def Supported (R : N → N → Prop) (active : N → Prop) :=
  ∀ x y, R x y → active y → active x

theorem removal {active : N → Prop} (rule : Supported R active)
    (path : Route R a b) (off : ¬active a) : ¬active b := by
  induction path with
  | same => exact off
  | step h _ ih => exact ih (fun on => off (rule _ _ h on))

theorem no_self (acyc : Acyclic R) (x : N) : ¬R x x :=
  fun h => acyc x x h (.same x)

-- Membership in every class closed under the rule "admit an item
-- once all its immediate prerequisites have been admitted".
def Grounded (R : N → N → Prop) (x : N) :=
  ∀ P : N → Prop, (∀ b, (∀ a, R a b → P a) → P b) → P x

def Foundation (R : N → N → Prop) :=
  ∀ S : N → Prop, (∃ x, S x) → ∃ x, S x ∧ ∀ y, S y → ¬R y x

theorem grounding_iff : (∀ x, Grounded R x) ↔ Foundation R := by
  constructor
  · rintro all S ⟨x,hx⟩
    apply Classical.byContradiction
    intro none
    refine all x (fun a => ¬S a) ?_ hx
    intro b prior hb
    exact none ⟨b,hb,fun a ha edge => prior a edge ha⟩
  · intro minimal x P closed
    apply Classical.byContradiction
    intro no
    obtain ⟨b,hb,first⟩ := minimal (fun t => ¬P t) ⟨x,no⟩
    exact hb (closed b fun a edge => Classical.byContradiction fun ha => first a ha edge)

theorem local_grounding : Grounded R a ↔ Acc R a := by
  constructor
  · exact fun h => h (Acc R) (fun y step => .intro y step)
  · intro h P closed
    induction h with
    | intro y _ ih => exact closed y ih

theorem well_founded_iff : WellFounded R ↔ Foundation R := by
  rw [← grounding_iff]
  exact ⟨fun wf x _ closed => wf.induction x closed,
    fun all => ⟨fun x => all x (Acc R) (fun y h => .intro y h)⟩⟩

theorem prior (edge : R a b) (route : Route R b c) : Relation.TransGen R a c := by
  induction route generalizing a with
  | same => exact .single edge
  | step e _ ih => exact .trans (.single edge) (ih e)

theorem no_cycles (foundation : Foundation R) : Acyclic R := by
  have trans := well_founded_iff.mp (well_founded_iff.mpr foundation).transGen
  intro x y h path
  obtain ⟨z,rfl,minimal⟩ := trans (fun t => t = x) ⟨x,rfl⟩
  exact minimal _ rfl (prior h path)

theorem has_source (ground : Grounded R b) : ∃ r, Source R r ∧ Route R r b := by
  refine ground (fun x => ∃ r, Source R r ∧ Route R r x) ?_
  intro x prior
  by_cases h : ∃ y, R y x
  · obtain ⟨y,edge⟩ := h
    obtain ⟨r,root,path⟩ := prior y edge
    exact ⟨r,root,join_routes path (.step edge (.same x))⟩
  · exact ⟨x,fun y e => h ⟨y,e⟩,.same x⟩

theorem productive_upstream (path : Route R a b) (out : Productive R b) : Productive R a := by
  cases path with
  | same => exact out
  | step h _ => exact ⟨_,h⟩

-- A single observed effect with an inductive derivation suffices.
theorem first_for_effect (edge : R a b) (ground : Grounded R b)
    {active : N → Prop} (rule : Supported R active) (on : active b) :
    ∃ r, First R r ∧ Route R r b ∧ active r := by
  have ga : Grounded R a := local_grounding.mpr ((local_grounding.mp ground).inv edge)
  obtain ⟨r,src,path⟩ := has_source ga
  have full := join_routes path (.step edge (.same b))
  exact ⟨r,⟨src,productive_upstream path ⟨b,edge⟩⟩,full,
    Classical.byContradiction fun off => removal rule full off on⟩

def CommonOrigin (R : N → N → Prop) :=
  ∀ x y, Productive R x → Productive R y → ∃ z, Route R z x ∧ Route R z y

def UniqueFirst (R : N → N → Prop) :=
  ∃ r, First R r ∧ ∀ s, First R s → s = r

theorem source_path (path : Route R a b) (root : Source R b) : a = b := by
  induction path with
  | same => rfl
  | step edge _ ih =>
    have eq := ih root
    exact False.elim (root _ (eq ▸ edge))

theorem uniqueness_criterion (foundation : Foundation R) (edge : R a b) :
    UniqueFirst R ↔ CommonOrigin R := by
  have all := grounding_iff.mpr foundation
  constructor
  · rintro ⟨r,_,only⟩ x y xp yp
    obtain ⟨u,U,ux⟩ := has_source (all x)
    obtain ⟨v,V,vy⟩ := has_source (all y)
    have er := only u ⟨U,productive_upstream ux xp⟩
    have ev := only v ⟨V,productive_upstream vy yp⟩
    exact ⟨r,er ▸ ux,ev ▸ vy⟩
  · intro shared
    obtain ⟨r,src,path⟩ := has_source (all a)
    have fr : First R r := ⟨src,productive_upstream path ⟨b,edge⟩⟩
    refine ⟨r,fr,fun s fs => ?_⟩
    obtain ⟨z,zs,zr⟩ := shared s r fs.2 fr.2
    exact (source_path zs fs.1).symm.trans (source_path zr fr.1)

-- Infinite regress. Every finite stretch can be disabled by removing
-- a particular prerequisite, although there is no first one.
def regress (i j : Nat) := j < i

theorem backwards {a' b' : Nat} (path : Route regress a' b') : b' ≤ a' := by
  induction path with
  | same => exact Nat.le_refl _
  | step edge _ ih => unfold regress at edge; omega

theorem cut (k : Nat) :
    ∃ active, Supported regress active ∧ ¬active k ∧ active (k+1) ∧ ¬active 0 := by
  have path : Route regress k 0 := by
    induction k with
    | zero => exact .same _
    | succ n ih => exact .step (Nat.lt_succ_self n) ih
  have rule : Supported regress (fun i => k < i) := by
    intro x y e h
    unfold regress at e
    omega
  exact ⟨_,rule,by omega,by omega,removal rule path (by omega)⟩

theorem endless :
    Acyclic regress ∧ (∀ i j k, regress i j → regress j k → regress i k) ∧
    regress 1 0 ∧ Supported regress (fun _ => True) ∧
    (¬∃ r, First regress r) ∧ (∀ x, ¬Grounded regress x) := by
  refine ⟨?_,fun _ _ _ ij jk => Nat.lt_trans jk ij,Nat.lt_succ_self 0,
    fun _ _ _ _ => trivial,?_,?_⟩
  · intro x y h path
    have hle := backwards path
    unfold regress at h
    omega
  · rintro ⟨r,src,_⟩
    exact src (r+1) (Nat.lt_succ_self _)
  · exact fun _ ground => ground (fun _ => False) (fun y prior => prior (y+1) (Nat.lt_succ_self _))

-- A finite series with one source. The names are relative to this model.
inductive Link where
  | hand | stick | stone

def height : Link → Nat
  | .hand => 0
  | .stick => 1
  | .stone => 2

def pushes (x y : Link) := height x + 1 = height y

theorem hand_stick_stone :
    Foundation pushes ∧ UniqueFirst pushes ∧
    (∀ p, Supported pushes p → ¬p .hand → ¬p .stone) := by
  refine ⟨well_founded_iff.mp ?_,⟨.hand,⟨?_,⟨.stick,rfl⟩⟩,?_⟩,?_⟩
  · exact Subrelation.wf (r := InvImage (· < ·) height)
      (fun h => Nat.lt_of_succ_le (Nat.le_of_eq h))
      (InvImage.wf height Nat.lt_wfRel.wf)
  · exact fun _ h => Nat.succ_ne_zero _ h
  · intro s hs
    cases s with
    | hand => rfl
    | stick => exact False.elim (hs.1 .hand rfl)
    | stone => exact False.elim (hs.1 .stick rfl)
  · intro p rule
    have step1 : pushes .hand .stick := rfl
    have step2 : pushes .stick .stone := rfl
    exact removal rule (.step step1 (.step step2 (.same _)))

-- Two independent inputs are both required for the same effect.
def joint (x y : Option Bool) := x ≠ none ∧ y = none

theorem two_sources :
    Foundation joint ∧ joint (some true) none ∧ joint (some false) none ∧
    First joint (some true) ∧ First joint (some false) ∧ ¬UniqueFirst joint := by
  have src (i : Bool) : First joint (some i) :=
    ⟨fun _ h => Option.some_ne_none _ h.2, ⟨none,by simp [joint]⟩⟩
  refine ⟨?_,by simp [joint],by simp [joint],src _,src _,?_⟩
  · apply grounding_iff.mp
    intro x P closed
    apply closed
    intro y h
    exact closed y fun _ e => False.elim (h.1 e.2)
  · rintro ⟨r,_,only⟩
    have eq := (only _ (src true)).trans (only _ (src false)).symm
    cases eq

end Reconstruction

end Philosophy.Arguments.SecondWay
end
