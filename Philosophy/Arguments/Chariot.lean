module

public import Philosophy.Arguments.Chariot.Readings
public import Philosophy.Arguments.Chariot.Comparison

/-!
# Nāgasena — The chariot and the self

Select the required roles by plane and assess their placement within each stream.
-/

@[expose] public section
namespace Philosophy.Arguments.Chariot

namespace Revision
open Comparison

open Reconstruction Aggregate
abbrev Mind := {r : Aggregate // r ≠ form}
abbrev Evidence := Yard Aggregate
def mental (w : Evidence) : Yard Mind :=
  ⟨fun x => w.raw (x.1.val,x.2), fun i x => w.fitted i (x.1.val,x.2),
   fun i _ h => w.included i _ h⟩
def noForm (w : Evidence) := ∀ b, ¬w.raw (form,b)
inductive Plane where | embodied | immaterial
open Plane
def grounds (m : Theory) (p : Plane) (w : Evidence) : Prop :=
  match p with
  | embodied => m.names w
  | immaterial => noForm w ∧ m.names (mental w)

theorem inherited (w : Evidence) (n : noForm w) :
    ¬ inventoryOnly.names w ∧ ¬ situated.names w := by
  have missing : ¬ stocked w := fun h => n _ (h form).choose_spec
  exact ⟨missing,fun k => missing (stock k)⟩

def records (place : Aggregate → Bool) : Evidence :=
  ⟨fun x => x.1 ≠ form ∧ x.2 = false,
   fun i x => (x.1 ≠ form ∧ x.2 = false) ∧ place x.1 = i,
   fun _ _ h => h.1⟩
def pieces : Aggregate → Bool | .feeling => true | _ => false
abbrev one := records (fun _ => false)
abbrev two := records pieces

theorem fixed (l : Aggregate → Bool) :
    noForm (records l) ∧ ¬inventoryOnly.names (records l) ∧
    ¬situated.names (records l) :=
  let n : noForm (records l) := fun _ h => h.1 rfl
  ⟨n,inherited _ n⟩

theorem stock_only (l : Aggregate → Bool) :
    grounds inventoryOnly immaterial (records l) :=
  ⟨(fixed l).1,fun r => ⟨false,r.property,rfl⟩⟩

theorem criterion (l : Aggregate → Bool) :
    grounds situated immaterial (records l) ↔
    ∀ r, r ≠ form → l r = l feeling := by
  constructor
  · rintro ⟨_,i,h⟩ r n
    exact ((h ⟨r,n⟩).choose_spec.2).trans
      ((h ⟨feeling,by intro e; cases e⟩).choose_spec.2).symm
  exact fun h => ⟨(fixed l).1,l feeling,fun r =>
    ⟨false,⟨r.property,rfl⟩,h _ r.property⟩⟩

theorem contrast : grounds situated immaterial one ∧ ¬grounds situated immaterial two ∧
    ¬grounds situated embodied one ∧ one.raw = two.raw :=
  ⟨(criterion _).mpr (fun _ _ => rfl),fun h =>
    Bool.false_ne_true ((criterion pieces).mp h perception (by intro e; cases e)),
   (fixed _).2.2,rfl⟩

theorem no_inventory : ¬ BasedOn (fun w : Evidence => w.raw) (grounds situated immaterial) :=
  fun h => contrast.2.1 (((designation_iff _ _).mp h one two rfl).mp contrast.1)

theorem robe_basis (s : Situation Aggregate) :
    (grounds situated embodied (embed s) ∧ s.occurred = true) ↔ Observable false s :=
  (and_congr_left (fun _ => transfer form s)).trans (report_iff _ _).symm

theorem panel : travel situated ∧ ¬ pile situated ∧ ¬ divided situated ∧
    installed situated ∧ ¬ substitute situated ∧ removed situated ∧
    ¬ material ∧ robes situated := third

def byStream (p : Bool → Plane) (w : Evidence) :=
  ∃ i, match p i with
    | embodied => built w i
    | immaterial => (∀ b, ¬w.fitted i (form,b)) ∧ built (mental w) i
def archive : Evidence :=
  ⟨fun _ => True, fun i x =>
    x.2 = i ∧ (i = true ∨ x.1 ≠ form),fun _ _ _ => trivial⟩
def place : Bool → Plane | false => immaterial | true => embodied

theorem archive_case : ¬grounds situated immaterial archive ∧
    built archive true ∧ byStream place archive ∧
    ¬built archive false ∧ built (mental archive) false :=
  let h : built (mental archive) false := fun r => ⟨false,rfl,.inr r.property⟩
  ⟨fun k => k.1 true trivial,fun _ => ⟨true,rfl,.inl rfl⟩,
   ⟨false,fun _ e => e.2.elim Bool.false_ne_true (fun n => n rfl),h⟩,
   fun k => (k form).choose_spec.2.elim Bool.false_ne_true (fun n => n rfl),h⟩

theorem clean (w : Evidence) (h : noForm w) :
    byStream (fun _ => immaterial) w ↔ grounds situated immaterial w :=
  ⟨fun ⟨i,_,b⟩ => ⟨h,i,b⟩,fun ⟨_,i,b⟩ =>
    ⟨i,fun x f => h x (w.included i _ f),b⟩⟩
theorem retest : byStream (fun _ => immaterial) one ∧
    ¬byStream (fun _ => immaterial) two ∧
    ∀ w : Evidence, byStream (fun _ => embodied) w ↔ situated.names w :=
  ⟨(clean _ (fixed _).1).mpr contrast.1,
    fun h => contrast.2.1 ((clean _ (fixed _).1).mp h),fun _ => Iff.rfl⟩

theorem first_alone : (∀ b, ¬archive.fitted false (form,b)) ∧
    built (mental archive) false :=
  ⟨fun _ e => e.2.elim Bool.false_ne_true (fun n => n rfl),archive_case.2.2.2.2⟩
end Revision

end Philosophy.Arguments.Chariot
end
