module

public import Philosophy.Arguments.MemoryIdentity.Readings
public import Philosophy.Arguments.MemoryIdentity.Comparison

/-!
# Locke and Reid — Memory and personal identity

Retain transitivity through the officer. Narrow certification by checking the rival
continuation independently of reports.
-/

@[expose] public section
namespace Philosophy.Arguments.MemoryIdentity

namespace Revision
open Comparison

open Reconstruction Reconstruction.Service
variable {W : Type} {F : Frame W}
abbrev Routes (X : Type) := Bool → Claim X

-- Only the left successor reports. Both routes, if they exist, carry
-- traces. The indexed report itself includes a claim to participation.
def route (branch : Bool) (i : Bool) (_ : Unit) := i = true ∨ branch = true
def report (i : Bool) (_ : Unit) := i = true
def record (branch : Bool) (o : Bool → Prop) : File (fixed Unit) where
  report := report
  trace := route branch
  coach := silent
  owner := fun i _ => o i
  says := fun _ _ _ _ => id
  shows := fun _ _ _ _ => id
  stays := fun _ _ _ _ => id
  keeps := fun _ _ _ _ => id

abbrev Rule := Bool → File (fixed Unit) → Prop
def plain : Rule := fun _ s => sourceRule s report automatic ()
def localTrace : Rule := fun b s => sourceRule s report (certified s (route b) silent) ()
def admissible (r : Rule) (b : Bool) (o : Bool → Prop) :=
  oneTime (record b o) () ∧ r b (record b o)
def permits (r : Rule) (b : Bool) := ∀ o, admissible r b o → o true

theorem compatible_old (b : Bool) :
    admissible plain b (fun i => i = true) ∧ admissible localTrace b (fun i => i = true) := by
  have one : oneTime (record b (fun i => i = true)) () :=
    fun _ _ h => Bool.false_ne_true h.2
  exact ⟨⟨one,fun _ _ _ _ h _ _ => h⟩,⟨one,fun _ _ _ _ h _ _ => h⟩⟩

theorem inherited : (permits plain false ∧ permits plain true) ∧
    (permits localTrace false ∧ permits localTrace true) := by
  have a : ∀ b, permits plain b :=
    fun b _ h => promotion (record b _) () report automatic h.2
      ⟨rfl,.inl rfl⟩ rfl trivial (fun _ _ c => c)
  have d : ∀ b, permits localTrace b :=
    fun b _ h => (guarded (record b _) () report (route b) silent h.2 ⟨rfl,.inl rfl⟩
      rfl (.inl rfl) (fun _ _ c => c) (fun _ _ c => c) h.1).1
  exact ⟨⟨a _,a _⟩,d _,d _⟩

def sole (F : Frame W) (r : Routes W) (i : Bool) (w : W) :=
  r i w ∧ neg F (r (!i)) w

def narrowed : Rule := fun b s =>
  sourceRule s report (certified s (sole (fixed Unit) (route b)) silent) ()

theorem revised : permits narrowed false ∧ ¬ permits narrowed true ∧
    admissible narrowed false (fun i => i = true) ∧ admissible narrowed true (fun _ => False) := by
  have none : admissible narrowed true (fun _ => False) :=
    ⟨fun _ _ h => h.1,fun u _ i _ _ k _ => k.2.1.2 u rfl (.inr rfl)⟩
  refine ⟨?_,fun h => h _ none,⟨(compatible_old false).1.1,fun _ _ _ _ h _ _ => h⟩,none⟩
  intro o h
  have ex : sole (fixed Unit) (route false) true () := by
    simp [sole,fixed,neg,route]
  exact (guarded (record false o) () report _ silent h.2 ⟨rfl,.inl rfl⟩ rfl ex
    (fun _ _ c => c) (fun _ _ c => c) h.1).1

def unique (r : Routes W) :=
  ∀ i w, r i w → ¬ r (!i) w

theorem unchanged (s : File F) (w : W) (f r c : Routes W)
    (g : ∀ i, up F (r i)) (u : unique r) :
    sourceRule s f (certified s (sole F r) c) w ↔ sourceRule s f (certified s r c) w := by
  constructor
  · intro h v k i t p e
    exact h v k i t p ⟨e.1,⟨e.2.1,fun z j => u i z (g i v z j e.2.1)⟩,e.2.2⟩
  exact fun h v k i t p e => h v k i t p ⟨e.1,e.2.1.1,e.2.2⟩

theorem restore (s : File F) (w : W) (f r c : Routes W)
    (rule : sourceRule s f (certified s (sole F r) c) w)
    (a : traced s true w) (b : f true w) (d : r true w)
    (e : neg F (r false) w) (n : neg F (c true) w)
    (z : neg F (s.coach true) w) (u : oneTime s w)
    (rel : Service → Service → Prop) (eq : Equivalence rel) (h : rel officer boy)
    (o : s.owner true w ↔ rel general officer) : rel general boy :=
  through_officer s w f (sole F r) c rule a b ⟨d,e⟩ n z u rel eq h o

theorem original :
    sourceRule dossier automatic (certified dossier (sole (fixed Unit) report) silent) () ∧
    Linked reid general boy ∧ ¬reid.recalls general boy := by
  have t := accepted
  have rule : sourceRule dossier automatic (certified dossier (sole (fixed Unit) report) silent) () :=
    fun _ _ i _ _ k _ => k.2.1.1
  have a := least reid_consistent
  exact ⟨rule,restore dossier () automatic report silent rule t.1 trivial rfl
    (fun _ _ e => Bool.false_ne_true e) t.2.1.2.2 t.2.2.1 t.2.2.2.1 _ a.same
    (a.sufficient rfl) ⟨fun _ => a.sufficient rfl,fun _ => rfl⟩,chain.2.2⟩

def later : Routes (Option Bool) := fun i w => i = true ∨ left w
theorem unresolved :
    later true none ∧ ¬ later false none ∧ ¬ sole fork later true none ∧
    sole fork later true (some false) ∧ ¬ sole fork later true (some true) := by
  simp [sole,later,neg,left,fork]

theorem vocal :
    ∀ o, let s := ordinary (fun _ => False) o
         oneTime s () →
         ¬ sourceRule s automatic (certified s automatic silent) () := by
  intro o s h p
  exact h () rfl ⟨p () rfl true ⟨trivial,trivial⟩ trivial
    ⟨trivial,trivial,fun _ _ a => a⟩ (fun _ _ a => a),
    p () rfl false ⟨trivial,trivial⟩ trivial
    ⟨trivial,trivial,fun _ _ a => a⟩ (fun _ _ a => a)⟩

theorem selective (i : Bool) :
    sole (fixed Unit) (route true) i () → False :=
  fun h => h.2 () rfl (.inr rfl)

def unresolvedOwners := ordinary (fun i => i = false) (fun _ => False)

theorem retained :
    dossier.owner true () ∧ dossier.coach false () ∧
    (∀ i, ¬ certified dossier (sole (fixed Unit) automatic) silent i ()) ∧
    (∀ i, traced unresolvedOwners i () ↔ traced dossier i ()) ∧
    (∀ i, unresolvedOwners.coach i () ↔ dossier.coach i ()) ∧
    oneTime unresolvedOwners () ∧ ¬ unresolvedOwners.owner true () ∧
    sourceRule unresolvedOwners automatic
      (certified unresolvedOwners (sole (fixed Unit) automatic) silent) () ∧
    ¬ sourceRule unresolvedOwners automatic (certified unresolvedOwners automatic silent) () ∧
    ¬ protocol unresolvedOwners () := by
  have nc : neg (fixed Unit) (unresolvedOwners.coach true) () :=
    fun _ _ t => Bool.false_ne_true t.symm
  refine ⟨rfl,rfl,fun _ k => k.2.1.2 () rfl trivial,fun _ => Iff.rfl,fun _ => Iff.rfl,
    fun _ _ h => h.1,id,fun v _ _ _ _ k _ => k.2.1.2 v rfl trivial,?_,?_⟩
  · exact fun h => h () rfl true ⟨trivial,trivial⟩ trivial
      ⟨trivial,trivial,fun _ _ k => k⟩ nc
  exact fun h => h () rfl true ⟨trivial,trivial⟩ nc

theorem coaching_does_not_restore (coach : Bool → Prop) :
    let s := ordinary coach (fun _ => False)
    ∀ i, ¬ certified s (sole (fixed Unit) (route true)) silent i () :=
  fun i h => selective i h.2.1
end Revision

end Philosophy.Arguments.MemoryIdentity
end
