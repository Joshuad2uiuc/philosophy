module

public import Philosophy.Arguments.Analyticity.Readings
public import Philosophy.Arguments.Analyticity.Comparison

/-!
# Quine — The attack on analyticity

Assess whether the other independently retained roles support a contrary continuation under a
successful theory.
-/

@[expose] public section
namespace Philosophy.Arguments.Analyticity

namespace Revision
open Comparison

open Reconstruction
variable {I K : Type}
structure Change (I K : Type) where
  role : I → K → Prop
  used : I → Prop
  success : Prop
  preserves : K → Prop
def fits (c : Change I K) (k : K) := ∀ i, c.used i → c.role i k
def picks (c : Change I K) (k : K) := fits c k ∧ ∀ l, fits c l → l = k
def rival (c : Change I K) := c.success ∧ ∃ k, picks c k ∧ ¬c.preserves k
def retains (u : Use) (c : Change I K) := current u ∧ ¬rival c
abbrev lesson := report true false

theorem flat : current lesson ∧ learned lesson ∧ corroborated lesson :=
  ⟨(independent ..).2.1.mpr rfl,(independent ..).1.mpr rfl,
   (independent ..).2.2.mpr ⟨rfl,rfl⟩⟩

inductive Role where | law | aliasLaw | first | second
open Role
abbrev Candidate := Bool × Bool
def trial (network : Bool) : Change Role Candidate where
  role
    | law | aliasLaw => fun k => k.1 = false ∨ k.2 = false
    | first => fun k => k.1 = true
    | second => fun k => k.2 = true
  used i := network = true ∧ (i = first ∨ i = second)
  success := True
  preserves k := k.1 = false ∨ k.2 = false

theorem network : picks (trial true) (true,true) ∧
    fits {trial true with used := (· = first)} (true,false) ∧
    fits {trial true with used := (· = second)} (false,true) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨_,rfl|rfl⟩ <;> rfl
  · rintro ⟨a,b⟩ h
    exact Prod.ext (h first ⟨rfl,.inl rfl⟩) (h second ⟨rfl,.inr rfl⟩)
  · rintro _ rfl; rfl
  rintro _ rfl; rfl

theorem alias_only : (∀ k, (trial false).role aliasLaw k ↔ (trial false).role law k) ∧
    ∀ k, ¬picks (trial false) k := by
  refine ⟨fun _ => Iff.rfl,fun k h => ?_⟩
  have z (l : Candidate) := h.2 l (fun _ t => (Bool.false_ne_true t.1).elim)
  exact Bool.false_ne_true (congrArg Prod.fst
    ((z (false,false)).trans (z (true,true)).symm))

theorem contrast : retains lesson (trial false) ∧ ¬retains lesson (trial true) :=
  ⟨⟨flat.1,fun ⟨_,k,h,_⟩ => alias_only.2 k h⟩,
    fun h => h.2 ⟨trivial,_,network.1,fun e => e.elim (Ne.symm Bool.false_ne_true) (Ne.symm Bool.false_ne_true)⟩⟩

theorem gap :
    retains lesson {trial true with used := (· = first)} ∧
    ∃ a b, fits {trial true with used := (· = first)} a ∧
      fits {trial true with used := (· = first)} b ∧
      (trial true).preserves a ∧ ¬(trial true).preserves b := by
  have e : fits {trial true with used := (· = first)} (true,true) :=
    fun _ h => by cases h; rfl
  refine ⟨⟨flat.1,?_⟩,_,_,network.2.1,e,.inr rfl,?_⟩
  · rintro ⟨_,k,t,_⟩
    exact Bool.false_ne_true (congrArg Prod.snd
      ((t.2 _ network.2.1).trans (t.2 _ e).symm))
  exact fun h => h.elim (Ne.symm Bool.false_ne_true) (Ne.symm Bool.false_ne_true)

def closedUse (u : Use) (c : Change I K) := current u ∧
  ((∀ i, ¬c.used i) ∨ (c.success ∧ (∃ k, fits c k) ∧ ∀ k, fits c k → c.preserves k))
def displaced (u : Use) (c : Change I K) := ¬current u ∨
  (c.success ∧ (∃ i, c.used i) ∧ (∃ k, fits c k) ∧ ∀ k, fits c k → ¬c.preserves k)
theorem separate (u : Use) (c : Change I K) :
    closedUse u c → ¬displaced u c := by
  rintro ⟨a,b⟩ (h | ⟨_,⟨i,t⟩,⟨k,z⟩,n⟩)
  · exact h a
  exact b.elim (fun e => e i t) (fun e => n k z (e.2.2 k z))

theorem refined :
    closedUse lesson (trial false) ∧ displaced lesson (trial true) ∧
    ¬closedUse lesson (trial true) := by
  have e : displaced lesson (trial true) := by
    refine .inr ⟨trivial,⟨first,rfl,.inl rfl⟩,⟨_,network.1.1⟩,fun k h => ?_⟩
    rw [network.1.2 _ h]
    exact fun t => t.elim (Ne.symm Bool.false_ne_true) (Ne.symm Bool.false_ne_true)
  exact ⟨⟨flat.1,.inl (fun _ h => Bool.false_ne_true h.1)⟩,e,fun t => separate _ _ t e⟩
theorem unresolved :
    let c := {trial true with used := (· = first)}
    ¬closedUse lesson c ∧ ¬displaced lesson c := by
  obtain ⟨a,b,p,q,m,n⟩ := gap.2
  exact ⟨fun h => h.2.elim (fun z => z first rfl) (fun z => n (z.2.2 b q)),
    fun h => h.elim (fun z => z flat.1) (fun z => z.2.2.2 a p m)⟩

def more (c : Change I K) : Change I (K × Bool) :=
  ⟨fun i k => c.role i k.1,c.used,c.success,fun k => c.preserves k.1⟩
theorem loose (c : Change I K) :
    (∀ k, ¬picks (more c) k) ∧
    (displaced lesson (more c) ↔ displaced lesson c) := by
  constructor
  · intro k h
    have e : (k.1,false) = (k.1,true) :=
      (h.2 (k.1,false) h.1).trans (h.2 (k.1,true) h.1).symm
    exact Bool.false_ne_true (congrArg Prod.snd e)
  constructor
  · rintro (t | ⟨a,b,⟨k,h⟩,p⟩)
    · exact .inl t
    exact .inr ⟨a,b,⟨k.1,h⟩,fun l v => p (l,false) v⟩
  rintro (t | ⟨a,b,⟨k,h⟩,p⟩)
  · exact .inl t
  exact .inr ⟨a,b,⟨(k,false),h⟩,fun l v => p l.1 v⟩

theorem duplication : retains lesson (more (trial true)) ∧
    displaced lesson (more (trial true)) :=
  ⟨⟨flat.1,fun ⟨_,_,h,_⟩ => (loose _).1 _ h⟩,(loose _).2.mpr refined.2.1⟩

theorem conflict (c : Change I K) (i : I) (h : c.used i) (t : ¬∃ k, fits c k) :
    ¬closedUse lesson c ∧ ¬displaced lesson c :=
  ⟨fun k => k.2.elim (fun f => f i h) (fun q => t q.2.1),
    fun k => k.elim (fun f => f flat.1) (fun q => t q.2.2.1)⟩

theorem original (u : Use) :
    closedUse u (trial false) ↔ current u :=
  ⟨And.left,fun h => ⟨h,.inl fun _ q => Bool.false_ne_true q.1⟩⟩
theorem returns :
    (¬determines (fun u => closedUse u (trial false)) (· ≠ Topic.further)) ∧
    ∀ d, closedUse (course d Topic.further) (trial false) ↔
      Substitute (license d) actual (fun _ => True) false true := by
  have eq : (fun u => closedUse u (trial false)) = current :=
    funext fun u => propext (original u)
  exact ⟨eq.symm ▸ (open_lesson current (.inl rfl)).1,
    fun d => (original _).trans ((open_lesson current (.inl rfl)).2 d)⟩

def scope (c : Change I K) : RangeOf Bool Unit :=
  fun v => Agree v false true ∨
    (c.success ∧ (∃ i, c.used i) ∧ (∃ k, fits c k ∧ ¬c.preserves k))

theorem circular (c : Change I K) :
    Substitute (scope c) actual Plain false true ∧
    (closedUse lesson c → Substitute (scope c) actual (fun _ => True) false true) ∧
    (displaced lesson c → ¬Substitute (scope c) actual (fun _ => True) false true) := by
  have a : Agree actual false true := fun _ => Iff.rfl
  have r := rich (show scope c actual from .inl a) false true
  refine ⟨(extensional ..).mpr a,?_,?_⟩
  · intro h
    apply r.mpr
    rintro _ (g|⟨_,⟨i,u⟩,k,t,z⟩)
    · exact g
    exact (h.2.elim (fun d => d i u) (fun d => z (d.2.2 k t))).elim
  rintro (t|⟨s,i,⟨k,p⟩,n⟩) g
  · exact t flat.1
  have b := r.mp g (fun v _ => v = false) (.inr ⟨s,i,k,p,n k p⟩)
  exact Bool.false_ne_true ((b ()).mp rfl).symm

end Revision

end Philosophy.Arguments.Analyticity
end
