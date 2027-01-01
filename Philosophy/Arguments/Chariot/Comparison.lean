module

public import Philosophy.Arguments.Chariot.Reconstruction

/-!
# Nāgasena — The chariot and the self

A part of this vehicle can be recognized through an assembled whole even when no additional
owner is admitted.
-/

@[expose] public section
namespace Philosophy.Arguments.Chariot

namespace Comparison
open Reconstruction
variable {R : Type}
structure Yard (R : Type) where
  raw : Token R → Prop
  fitted : Bool → Token R → Prop
  included : ∀ i x, fitted i x → raw x

def stocked (w : Yard R) := ∀ r, ∃ b, w.raw (r,b)
def built (w : Yard R) (i : Bool) := ∀ r, ∃ b, w.fitted i (r,b)
def vehicle (w : Yard R) := ∃ i, built w i
def has (w : Yard R) (x : Token R) := ∃ i, built w i ∧ w.fitted i x

theorem stock {w : Yard R} (h : vehicle w) : stocked w := by
  obtain ⟨i,b⟩ := h
  intro r
  obtain ⟨x,k⟩ := b r
  exact ⟨x,w.included i _ k⟩

def embed (s : Situation R) : Yard R :=
  ⟨inventory s,fun i x => inventory s x ∧ s.joined = true ∧ i = false,fun _ _ h => h.1⟩

theorem transfer (r : R) (s : Situation R) : vehicle (embed s) ↔ Applies s := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨fun t => (h t).choose_spec.1.1,(h r).choose_spec.2.1⟩
  exact fun h => ⟨false,fun t => ⟨s.version t,⟨h.1 t,rfl⟩,h.2,rfl⟩⟩
open Vehicle
abbrev Y := Yard Vehicle
def exclusive (w : Y) := ∀ i j x, w.fitted i x → w.fitted j x → i = j
def reserve (w : Y) (i : Bool) (x : Token Vehicle) :=
  w.raw x ∧ ∀ j, w.fitted j x → j = i
def bare (w : Y) := ∀ i x, ¬ w.fitted i x
def scattered (w : Y) := (∀ r, ∃ i b, w.fitted i (r,b)) ∧ ¬ vehicle w
def line : Vehicle → Bool
  | .wheels => true
  | _ => false
def loose : Y := ⟨fun x => x.2 = false,fun _ _ => False,fun _ _ h => h.elim⟩
def split : Y := ⟨loose.raw,fun i x => x.2 = false ∧ line x.1 = i,fun _ _ h => h.1⟩
def spare : Y := ⟨fun _ => True,fun i x => x.2 = false ∧ i = false,fun _ _ _ => trivial⟩
abbrev wheel : Token Vehicle := (.wheels,true)
abbrev old : Token Vehicle := (.wheels,false)

theorem yards :
    stocked loose ∧ bare loose ∧ reserve loose false old ∧
    scattered split ∧ exclusive split ∧ stocked split ∧
    built spare false ∧ exclusive spare ∧ reserve spare false wheel ∧
    (∀ i, ¬ spare.fitted i wheel) := by
  refine ⟨fun _ => ⟨false,rfl⟩,fun _ _ h => h,⟨rfl,fun _ h => h.elim⟩,
    ⟨fun r => ⟨line r,false,rfl,rfl⟩,?_⟩,fun _ _ _ h k => h.2.symm.trans k.2,
    fun _ => ⟨false,rfl⟩,fun _ => ⟨false,rfl,rfl⟩,fun _ _ _ h k => h.2.trans k.2.symm,
    ⟨trivial,?_⟩,?_⟩
  · rintro ⟨i,h⟩
    exact (by decide : false ≠ true) ((h axle).choose_spec.2.trans (h wheels).choose_spec.2.symm)
  · exact fun _ h => (Bool.false_ne_true h.1.symm).elim
  exact fun _ h => Bool.false_ne_true h.1.symm

structure Theory where
  names : {T : Type} → Yard T → Prop
  part : Y → Bool → Token Vehicle → Prop

def travel (m : Theory) := ∀ s : Situation Vehicle, Applies s → s.occurred = true →
  m.names (embed s) ∧ Observable false s
def pile (m : Theory) := ∀ w : Y, stocked w → bare w → m.names w
def divided (m : Theory) := ∀ w : Y, scattered w → m.names w
def installed (m : Theory) := ∀ (w : Y) i b, exclusive w → built w i → w.fitted i (axle,b) →
  m.part w i (axle,b)
def substitute (m : Theory) := ∀ (w : Y) i b, built w i → reserve w i (wheels,b) →
  (∀ j, ¬ w.fitted j (wheels,b)) → m.part w i (wheels,b)
def removed (m : Theory) := ∀ (w : Y) i b, bare w → reserve w i (wheels,b) →
  ∀ x, ¬ m.part w i x
def material := ∀ (w : Y) i b, bare w → reserve w i (wheels,b) → ∀ x, ¬ w.raw x
def robes (m : Theory) := ∀ s : Situation Aggregate, Applies s → s.occurred = true →
  ¬ Extra Aggregate false → m.names (embed s) ∧ Observable false s

def inventoryOnly : Theory := ⟨stocked,reserve⟩
def assembly : Theory := ⟨vehicle,reserve⟩

theorem reports (m : Theory) (h : ∀ {T : Type} (w : Yard T), vehicle w → m.names w) :
    travel m ∧ robes m :=
  ⟨fun s a b => ⟨h _ ((transfer axle s).mpr a),(report_iff _ _).mpr ⟨a,b⟩⟩,
   fun s a b _ => ⟨h _ ((transfer Aggregate.form s).mpr a),(report_iff _ _).mpr ⟨a,b⟩⟩⟩

theorem no_material : ¬ material :=
  fun h => h _ _ _ yards.2.1 yards.2.2.1 old rfl

theorem first :
    travel inventoryOnly ∧ pile inventoryOnly ∧ divided inventoryOnly ∧
    installed inventoryOnly ∧ substitute inventoryOnly ∧ ¬ removed inventoryOnly ∧
    ¬ material ∧ robes inventoryOnly := by
  have h := reports inventoryOnly (fun _ => stock)
  refine ⟨h.1,fun _ a _ => a,?_,?_,fun _ _ _ _ a _ => a,
    fun r => r _ _ _ yards.2.1 yards.2.2.1 old yards.2.2.1,no_material,h.2⟩
  · intro w d r
    obtain ⟨i,b,m⟩ := d.1 r
    exact ⟨b,w.included i _ m⟩
  exact fun w i _ e _ m => ⟨w.included i _ m,fun j p => e j i _ p m⟩

theorem second :
    travel assembly ∧ ¬ pile assembly ∧ ¬ divided assembly ∧
    installed assembly ∧ substitute assembly ∧ ¬ removed assembly ∧
    ¬ material ∧ robes assembly := by
  have h := reports assembly (fun _ a => a)
  obtain ⟨s,b,_,d,_⟩ := yards
  obtain ⟨_,_,_,a,x,y,_⟩ := first
  refine ⟨h.1,?_,fun k => d.2 (k split d),a,x,y,no_material,h.2⟩
  intro k
  obtain ⟨i,z⟩ := k loose s b
  obtain ⟨u,m⟩ := z axle
  exact b i _ m
def current (w : Y) (i : Bool) (x : Token Vehicle) := built w i ∧ w.fitted i x
def situated : Theory := ⟨vehicle,current⟩

theorem reverse (w : Y) (i : Bool) :
    (¬ built w i) ↔ ∀ x, ¬ current w i x := by
  refine ⟨fun h _ k => h k.1,fun no h => ?_⟩
  obtain ⟨b,m⟩ := h axle
  exact no _ ⟨h,m⟩

theorem third :
    travel situated ∧ ¬ pile situated ∧ ¬ divided situated ∧
    installed situated ∧ ¬ substitute situated ∧ removed situated ∧
    ¬ material ∧ robes situated := by
  obtain ⟨t,p,d,_,_,_,nm,r⟩ := second
  obtain ⟨_,_,_,_,_,_,s,_,a,x⟩ := yards
  exact ⟨t,p,d,fun _ _ _ _ h m => ⟨h,m⟩,
    fun k => x false (k spare false true s a x).2,
    fun _ i _ h _ _ m => h i _ m.2,nm,r⟩

def rack (active : Bool → Bool) (swap : Bool) : Y :=
  ⟨fun _ => True,fun i x => active i = true ∧ x.2 = (i ^^ (line x.1 && swap)),fun _ _ _ => trivial⟩

theorem arrangement (a : Bool → Bool) (b : Bool) :
    exclusive (rack a b) ∧
    (∀ i, built (rack a b) i ↔ a i = true) ∧
    (∀ i r u v, (rack a b).fitted i (r,u) → (rack a b).fitted i (r,v) → u = v) := by
  refine ⟨?_,fun i => ⟨fun h => (h axle).choose_spec.1,fun e r =>
    ⟨i ^^ (line r && b),e,rfl⟩⟩,fun _ _ _ _ h k => h.2.trans k.2.symm⟩
  intro i j x f g
  have h : (i ^^ (line x.1 && b)) = (j ^^ (line x.1 && b)) := f.2.symm.trans g.2
  cases i <;> cases j <;> cases e : (line x.1 && b) <;> simp_all

def start := rack (fun _ => true) false
def swapped := rack (fun _ => true) true
def left := rack id true

theorem change :
    exclusive start ∧ exclusive swapped ∧ exclusive left ∧
    (∀ i, built start i ∧ built swapped i) ∧
    current start false old ∧ current swapped true old ∧ ¬ current swapped false old ∧
    has swapped old ∧ vehicle left ∧ (∀ x, ¬ current left false x) ∧
    current left true old ∧ (∀ x, left.raw x) := by
  have a := arrangement (fun _ => true) false
  have b := arrangement (fun _ => true) true
  have c := arrangement id true
  have w := (b.2.1 true).mpr rfl
  have u := (c.2.1 true).mpr rfl
  refine ⟨a.1,b.1,c.1,fun i => ⟨(a.2.1 i).mpr rfl,(b.2.1 i).mpr rfl⟩,
    ⟨(a.2.1 false).mpr rfl,rfl,rfl⟩,⟨w,rfl,rfl⟩,?_,
    ⟨true,w,rfl,rfl⟩,⟨true,u⟩,(reverse _ _).mp ?_,⟨u,rfl,rfl⟩,fun _ => trivial⟩
  · exact fun h => Bool.false_ne_true h.2.2
  exact fun h => Bool.false_ne_true ((c.2.1 false).mp h)

theorem identify (w : Y) (e : exclusive w) (x : Token Vehicle) :
    has w x ↔ ∃ i, current w i x ∧ ∀ j, current w j x → j = i := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,h,fun j z => e j i x z.2 h.2⟩
  exact fun ⟨i,h,_⟩ => ⟨i,h⟩

theorem member (s : Situation Vehicle) (a : Applies s) (x : Token Vehicle) :
    current (embed s) false x ↔ inventory s x :=
  ⟨fun h => h.2.1,fun h =>
    ⟨fun r => ⟨s.version r,⟨a.1 r,rfl⟩,a.2,rfl⟩,h,a.2,rfl⟩⟩
end Comparison

end Philosophy.Arguments.Chariot
end
