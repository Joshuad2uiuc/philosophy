module

public import Philosophy.Arguments.ShipOfTheseus.Reconstruction

/-!
# Plutarch and Hobbes — The Ship of Theseus

Which claim to strict ship identity survives when a repair may interrupt the capacity to sail?
-/

@[expose] public section
namespace Philosophy.Arguments.ShipOfTheseus

namespace Comparison

structure Kit where
  hull : Bool
  bolt : Bool
  rudder : Bool
  shaft : Bool
  deriving DecidableEq
-- false indicates the original token in each of four positions.
def original : Kit := ⟨false,false,false,false⟩
def fresh : Kit := ⟨true,true,true,true⟩
def plank : Kit := { original with hull := true }
def blade : Kit := { original with rudder := true, shaft := true }
structure Path where
  states : List (Option Kit)
  endKit : Kit
-- Only intermediate stations go into states. none records lost sailing capacity.
def live (x : Path) := none ∉ x.states
def restored (x : Path) := x.endKit = original
def either (x : Path) := live x ∨ restored x
def idle : Path := ⟨[], original⟩
def partialFix : Path := ⟨[some original], plank⟩
def gap (k : Kit) : Path := ⟨[none], k⟩
def phased : Path := ⟨[some { original with rudder := true }], blade⟩
def dismantle : Path := ⟨[none, none, none], original⟩
def sail : Path := ⟨[some plank, some {plank with bolt := true},
    some {plank with bolt := true, rudder := true}], fresh⟩
def dock : Path := ⟨[none, none, none], original⟩

theorem local_tests :
    (live idle ∧ live partialFix ∧ ¬live (gap blade) ∧ live phased ∧
      ¬live (gap original) ∧ ¬live dismantle) ∧
    (restored idle ∧ ¬restored partialFix ∧ ¬restored (gap blade) ∧
      ¬restored phased ∧ restored (gap original) ∧ restored dismantle) ∧
    (either idle ∧ either partialFix ∧ ¬either (gap blade) ∧
      either phased ∧ either (gap original) ∧ either dismantle) := by
  simp [either, live, restored, idle, partialFix, gap, phased, dismantle, plank, blade, original]

def distinct (X Y : Path) := X.endKit ≠ Y.endKit
noncomputable def label (p : Path → Prop) (x : Path) : Option Kit :=
  open Classical in if p x then none else some x.endKit

open Classical
theorem realizes (p : Path → Prop) (base : p idle) (x : Path) :
    label p x = label p idle ↔ p x := by
  by_cases h : p x <;> simp [label, base, h]

theorem apart (p : Path → Prop) {x y : Path} (h : distinct x y) :
    label p x ≠ label p y ↔ ¬ (p x ∧ p y) := by
  unfold distinct at h
  by_cases a : p x <;> by_cases b : p y <;> simp [label, a,b,h]

theorem two :
    distinct sail dock ∧ live sail ∧ ¬live dock ∧ ¬restored sail ∧ restored dock ∧
    label live sail ≠ label live dock ∧ label restored sail ≠ label restored dock ∧
    ¬∃ f : Path → Nat, f sail ≠ f dock ∧ ∀ x, either x → f x = f idle := by
  have h : distinct sail dock := by simp [sail,dock,distinct,fresh,original]
  have a : live sail := by simp [live,sail]
  have b : ¬live dock := by simp [live,dock]
  have c : ¬restored sail := by simp [sail,restored,fresh,original]
  have d : restored dock := rfl
  refine ⟨h,a,b,c,d,(apart _ h).2 (fun p => b p.2),
    (apart _ h).2 (fun p => c p.1),?_⟩
  rintro ⟨f,ne,H⟩
  exact ne ((H _ (.inl a)).trans (H _ (.inr d)).symm)

theorem archive (n : Nat) (pos : 0 < n) :
    Reconstruction.separates (Reconstruction.changes (n := n)) ∧
    ¬Reconstruction.preserves (Reconstruction.changes (n := n)) (fun _ => True) ∧
    Reconstruction.separates (Reconstruction.lineage (n := n)) ∧
    ¬Reconstruction.restores (Reconstruction.lineage (n := n)) :=
  ⟨(Reconstruction.material pos).1, Reconstruction.hobbes (Reconstruction.material pos).1
    (Reconstruction.material pos).2.1, (Reconstruction.continuity n).1, (Reconstruction.continuity n).2.2⟩

def prioritize (field : Path → Prop) (x : Path) :=
  restored x ∨ (live x ∧ ¬∃ y, field y ∧ restored y)
def alone (x : Path) (y : Path) := y = x
def fleet (x : Path) := x = sail ∨ x = dock

theorem sole (x : Path) : prioritize (alone x) x ↔ either x := by
  simp [prioritize, alone, either]
  by_cases h : restored x <;> simp [h]

theorem revised :
    prioritize (alone idle) idle ∧ prioritize (alone partialFix) partialFix ∧
    ¬prioritize (alone (gap blade)) (gap blade) ∧ prioritize (alone phased) phased ∧
    prioritize (alone (gap original)) (gap original) ∧
    prioritize (alone dismantle) dismantle ∧ ¬prioritize fleet sail ∧ prioritize fleet dock ∧
    label (prioritize fleet) sail ≠ label (prioritize fleet) dock := by
  have f := local_tests.2.2
  have a : ¬prioritize fleet sail := by
    rintro (h|h)
    · exact two.2.2.2.1 h
    · exact h.2 ⟨dock, .inr rfl, rfl⟩
  simp only [sole]
  exact ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2, a,
     .inl rfl, (apart _ two.1).mpr (fun h => a h.1)⟩

theorem feasible {F : Path → Prop} :
    (∀ x y, F x → F y → distinct x y →
      label (prioritize F) x ≠ label (prioritize F) y) ↔
    ((¬∃ z, F z ∧ restored z) →
      ∀ x y, F x → F y → live x → live y → x.endKit = y.endKit) := by
  constructor
  · intro h none x y a b u v
    apply Classical.byContradiction
    intro e
    exact (apart _ e).mp (h x y a b e) ⟨.inr ⟨u,none⟩, .inr ⟨v,none⟩⟩
  · intro h x y a b e
    refine (apart _ e).mpr ?_
    rintro ⟨u|⟨u,n⟩,v|⟨v,m⟩⟩
    · exact e (Eq.trans u (Eq.symm v))
    · exact m ⟨x,a,u⟩
    · exact n ⟨y,b,v⟩
    · exact e (h n x y a b u v)

theorem delayed {A : Type} (start yesterday today rival : A)
    (first : yesterday = start ↔ prioritize (alone sail) sail)
    (second : rival = start ↔ prioritize fleet dock)
    (different : today ≠ rival) : yesterday ≠ today :=
  fun h => different (h.symm.trans
    ((first.mpr ((sole _).mpr (.inl two.2.1))).trans (second.mpr (.inl rfl)).symm))

theorem ahead :
    prioritize (alone sail) sail ∧ ¬prioritize fleet sail ∧
    label (prioritize (alone sail)) sail ≠ label (prioritize fleet) sail := by
  have h := (sole _).mpr (.inl two.2.1)
  have q := revised.2.2.2.2.2.2.1
  exact ⟨h,q,by simp [label,h,q]⟩

end Comparison

end Philosophy.Arguments.ShipOfTheseus
end
