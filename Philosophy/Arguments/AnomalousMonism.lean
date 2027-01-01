module

public import Philosophy.Arguments.AnomalousMonism.Readings
public import Philosophy.Arguments.AnomalousMonism.Comparison

/-!
# Davidson — Anomalous monism

A name transfers at exact coincidence within the event category. A coincident object can help
if a physical description isolates the relevant event region.
-/

@[expose] public section
namespace Philosophy.Arguments.AnomalousMonism

namespace Revision

open Comparison Reconstruction
variable {T W R : Type}

def base (r : Route) (_otherEvent : Bool) := entails r coarse false

theorem prior : base both true = false ∧ base both false = false ∧
    base predication true = true ∧ base predication false = true ∧
    fits both coarse false ⟨false,true,false⟩ = true := by decide

def addName (r : Route) (e : Entry) (u givenName : Bool) :=
  rows.all fun w => !fits r e u w || (givenName && !w.name) || goal r w

def namedAt (sameSort formRegionTerm : Bool) :=
  addName both coarse false (sameSort || formRegionTerm)

theorem refined :
    namedAt true false = true ∧ namedAt false false = false ∧
    namedAt false true = true ∧
    fits both coarse false ⟨true,true,false⟩ = true := by decide

def regions (event : T → Prop) (area : T → R) :=
  ∀ x y, event x → event y → area x = area y → x = y

theorem identical (s : Model T W) (event : T → Prop) (area : T → R)
    (rule : regions event area) (x y : T) (a : event x) (b : event y)
    (c : area x = area y) (n : s.Physical y) : s.Physical x :=
  (rule x y a b c).symm ▸ n

theorem derived (s : Model T W) (event : T → Prop) (area : T → R)
    (rule : regions event area) (x y : T) (a : event x)
    (c : area x = area y) (d : W) (p : s.language d = .physical)
    (f : ∀ z, s.fits d z ↔ event z ∧ area z = area y) : s.Physical x := by
  refine ⟨d,p,(f x).mpr ⟨a,c⟩,?_⟩
  intro z hz
  obtain ⟨b,h⟩ := (f z).mp hz
  exact rule z x b a (h.trans c.symm)

inductive Token where
  | change | remote | cloud | effectOf
  deriving DecidableEq
open Token

def location : Token → Nat
  | change | cloud => 0
  | remote => 1
  | effectOf => 2

def occurs (x : Token) := x ≠ cloud

theorem local_identity : regions occurs location := by
  intro x y
  cases x <;> cases y <;> simp [occurs,location]

inductive Word where
  | common | result | label | pinpoint | deciding
open Word

def frame (otherEvent rich : Bool) : Model Token Word where
  causes x y := (x = change ∨ x = remote) ∧ y = effectOf
  fits d x := match d with
    | common => x = change ∨ x = remote
    | result => x = effectOf
    | label => x = if otherEvent then change else cloud
    | pinpoint => rich = true ∧ occurs x ∧ location x = location cloud
    | deciding => x = change
  language d := match d with
    | deciding => .mental
    | _ => .physical
  candidate d e := d = common ∧ e = result

theorem cases_fit (k j : Bool) :
    Covered (frame k j) change effectOf ∧
    (frame k j).Mental change ∧
    (frame k j).Interacts change ∧
    (frame k j).Physical (if k then change else cloud) := by
  refine ⟨⟨common,result,⟨⟨rfl,rfl⟩,fun x h => ⟨effectOf,⟨h,rfl⟩,rfl⟩⟩,
    Or.inl rfl,rfl,rfl,rfl⟩,⟨deciding,rfl,rfl,fun _ h => h⟩,
    ⟨effectOf,⟨result,rfl,rfl,fun _ h => h⟩,Or.inl ⟨Or.inl rfl,rfl⟩⟩,
    ⟨label,rfl,rfl,fun _ h => h⟩⟩

theorem contrast (k j : Bool) :
    (frame k j).Physical change ↔ k = true ∨ j = true := by
  constructor
  · rintro ⟨d,p,h,u⟩
    cases d
    · exact False.elim (by have a : remote = change := u remote (Or.inr rfl); contradiction)
    · contradiction
    · cases k
      · contradiction
      · exact Or.inl rfl
    · exact Or.inr h.1
    · contradiction
  · rintro (rfl|rfl)
    · exact (cases_fit true j).2.2.2
    · exact derived _ _ _ local_identity change cloud (by unfold occurs; decide) rfl pinpoint rfl
        (fun z => by simp [frame])

theorem conservative (r : Route) (e : Entry) (u : Bool) :
    addName r e u false = entails r e u := by
  simp [addName,entails]

theorem restored :
    (addName both source false false,addName both effect false false,
     addName both biological false false,addName both coarse false false,
     addName both complete true false,addName both participant true false) =
    (true,true,false,false,true,false) ∧
    double both true = true ∧ double both false = false := by
  simp only [conservative]
  exact ⟨Comparison.integrated.1, Comparison.integrated.2.2.1,
      Comparison.integrated.2.2.2.1⟩

theorem local_precision (s : Model T W) (ev : T → Prop) (area : T → R)
    (rule : regions ev area) (x y : T) (a : ev x) (c : area x = area y)
    (d : W) (nearby : R → R → Prop) (self : nearby (area y) (area y))
    (f : ∀ z, s.fits d z ↔ ev z ∧ nearby (area z) (area y)) :
    s.Names d x ↔ ∀ z, ev z → nearby (area z) (area y) → area z = area y := by
  constructor
  · intro h z b n
    exact (congrArg area (h.2 z ((f z).mpr ⟨b,n⟩))).trans c
  · intro h
    refine ⟨(f x).mpr ⟨a,by rw [c]; exact self⟩,?_⟩
    intro z hz
    obtain ⟨b,n⟩ := (f z).mp hz
    exact rule z x b a ((h z b n).trans c.symm)

theorem nearby_cloud :
    (∀ z, (frame false false).fits common z ↔ occurs z ∧
      location z ≤ location cloud + 1) ∧
    ¬(frame false false).Names common change ∧
    ¬(frame false false).Physical change := by
  refine ⟨?_,fun h => ?_,by simp [contrast]⟩
  · intro z
    cases z <;> simp [frame,occurs,location]
  · have e : remote = change := h.2 remote (Or.inr rfl)
    contradiction

end Revision

end Philosophy.Arguments.AnomalousMonism
end
