module

public import Philosophy.Arguments.Lottery.Reconstruction

/-!
# Kyburg — The lottery paradox

Is the indicated claim warranted after considering conflicting reasons?
-/

@[expose] public section
namespace Philosophy.Arguments.Lottery

namespace Comparison

open Reconstruction

variable {T W : Type}

def satisfies (means : T → W → Prop) (includeIt : T → Prop) :=
  ∃ w, ∀ i, includeIt i → means i w

def minimal (means : T → W → Prop) (group : T → Prop) :=
  ¬ satisfies means group ∧ ∀ i, group i →
    satisfies means (fun j => group j ∧ j ≠ i)

def survives (means : T → W → Prop) (eligible : T → Prop) (i : T) :=
  eligible i ∧ ¬∃ g, g i ∧ (∀ j, g j → eligible j) ∧ minimal means g

theorem original (i : T) :
    minimal (@lose T) (fun _ => True) ∧
    ¬survives (@lose T) (fun _ => True) i := by
  have h : minimal (@lose T) (fun _ => True) := by
    exact ⟨fun ⟨w,e⟩ => e w trivial rfl,
      fun j _ => ⟨j,fun k v => Ne.symm v.2⟩⟩
  exact ⟨h,fun s => s.2 ⟨_,trivial,fun _ _ => trivial,h⟩⟩

theorem unchanged (means : T → W → Prop) (eligible : T → Prop)
    (s : satisfies means eligible) (i : T) (e : eligible i) : survives means eligible i := by
  obtain ⟨w,h⟩ := s
  exact ⟨e,fun ⟨_,_,sub,m⟩ => m.1 ⟨w,fun j v => h j (sub _ v)⟩⟩

inductive PolicyKind where
  | separate | together | prior
  deriving DecidableEq
open PolicyKind

def ready (r : PolicyKind) (means : T → W → Prop) (cut : T → Prop) (i : T) :=
  match r with
  | separate => True
  | together => survives means (fun _ => True) i
  | prior => survives means (fun j => ¬cut j) i

def warrant (r : PolicyKind) (means : T → W → Prop) (cut query : T → Prop) :=
  satisfies means query ∧ ∀ i, query i → ready r means cut i

def asks (r : PolicyKind) (cut : T → Prop) (q : T → Prop) :=
  warrant r (@lose T) cut q

def one (i : T) := fun j => j = i
def uncut (_ : T) := False

theorem present (r : PolicyKind) (i : T) (j : T) (ne : i ≠ j) :
    asks r uncut (one i) ↔ r = separate := by
  constructor
  · intro h
    have x := h.2 i rfl
    cases r
    · rfl
    · exact False.elim ((original i).2 x)
    · exact False.elim (x.2 ⟨_,trivial,fun _ _ e => e,(original i).1⟩)
  · rintro rfl
    exact ⟨⟨j,by intro t h; unfold one at h; exact h.symm ▸ Ne.symm ne⟩,fun _ _ => trivial⟩

theorem lot (r : PolicyKind) :
    (asks r uncut (one (7 : Fin 1000000)) ↔ r = separate) ∧
    ¬ asks r uncut (fun _ : Fin 1000000 => True) := by
  exact ⟨present r _ 0 (by decide),fun h => (original (7 : Fin 1000000)).1.1 h.1⟩

def independent : Option T → T × Bool → Prop
  | none, w => w.2 = true
  | some i, w => w.1 ≠ i

theorem extra (r : PolicyKind) (i : T) :
    warrant r (@independent T) uncut (one none) := by
  have h : survives (@independent T) (fun _ => True) none := by
    refine ⟨trivial,?_⟩
    rintro ⟨g,hn,_,bad⟩
    obtain ⟨w,e⟩ := bad.2 none hn
    apply bad.1
    refine ⟨(w.1,true),?_⟩
    rintro (_|j) v
    · rfl
    · exact e _ ⟨v,by simp⟩
  refine ⟨⟨(i,true),?_⟩,?_⟩
  · intro j u
    unfold one at u
    rw [u]
    rfl
  · intro j u
    unfold one at u
    rw [u]
    cases r
    · trivial
    · exact h
    · exact ⟨fun e => e,fun ⟨g,v,_,m⟩ => h.2 ⟨g,v,fun _ _ => trivial,m⟩⟩

theorem channel :
    asks separate (one false) (one false) ∧
    asks separate (one false) (one true) ∧
    ¬asks together (one false) (one false) ∧
    ¬asks together (one false) (one true) ∧
    ¬asks prior (one false) (one false) ∧
    asks prior (one false) (one true) := by
  have easy (i : Bool) : satisfies (@lose Bool) (one i) := by
    refine ⟨!i,?_⟩
    intro j h
    unfold one at h
    subst j
    simp [lose]
  refine ⟨⟨easy _,fun _ _ => trivial⟩, ⟨easy _,fun _ _ => trivial⟩,
    fun h => (original false).2 (h.2 false rfl),
    fun h => (original true).2 (h.2 true rfl),
    fun h => (h.2 false rfl).1 rfl, easy _,?_⟩
  intro i u
  exact unchanged (@lose Bool) (fun j => j ≠ false) ⟨false,fun _ e => Ne.symm e⟩ i (by unfold one at u; grind)

def page : Option T → (T → Prop) → Prop
  | none, assignment => ∃ i, ¬assignment i
  | some i, assignment => assignment i

theorem conflict : minimal (@page T) (fun _ => True) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨i,k⟩ := h none trivial
    exact k (h (some i) trivial)
  · rintro (_|i) _
    · refine ⟨fun _ => True,?_⟩
      rintro (_|_) j
      · exact False.elim (j.2 rfl)
      · trivial
    · refine ⟨fun j => j ≠ i,?_⟩
      rintro (_|j) h
      · exact ⟨i,fun t => t rfl⟩
      · exact fun e => h.2 (congrArg some e)

def remaining (backup : Bool) (i : Option T) := i = none ∧ backup = false
def allPages (r : PolicyKind) (backup : Bool) (U : Type) :=
  warrant r (@page U) (remaining backup) (fun i => i ≠ none)

theorem preface (i : T) :
    allPages separate false T ∧ ¬allPages together false T ∧
    allPages prior false T ∧ ¬allPages prior true T := by
  have good : satisfies (@page T) (fun j => j ≠ none) := by
    refine ⟨fun _ => True,?_⟩
    rintro (_|_) h
    · exact False.elim (h rfl)
    · trivial
  refine ⟨⟨good,fun _ _ => trivial⟩,?_,⟨good,?_⟩,?_⟩
  · intro h
    exact (h.2 (some i) (by simp)).2 ⟨_,trivial,fun _ _ => trivial,conflict⟩
  · intro j u
    apply unchanged (@page T) (fun j => ¬remaining false j)
    · exact ⟨fun _ => True,by rintro (_|_) h; exact False.elim (h ⟨rfl,rfl⟩); trivial⟩
    · exact fun e => u e.1
  · intro h
    exact (h.2 (some i) (by simp)).2 ⟨_,trivial,fun _ _ e => Bool.false_ne_true e.2.symm,conflict⟩

theorem color_tie (r : PolicyKind) :
    asks r uncut (one true) ↔ r = separate := present r _ false (by decide)

theorem erratum (r : PolicyKind) :
    asks r uncut (one (0 : Fin 100)) ↔ r = separate :=
  present r _ 1 (by decide)

/-- Product counts with 100 equiprobable symbols per coordinate,
    one symbol marking error. Exactly one error instead gives 100
    outcomes, indexed by the erroneous page. -/
def productCounts (n : Nat) := (99^n : Nat) * 100^(100-n)
def exactlyOne (n : Nat) := 100-n

theorem conditional :
    productCounts 1 * exactlyOne 0 = exactlyOne 1 * productCounts 0 ∧
    0 < productCounts 99 ∧ productCounts 100 * 100 = productCounts 99 * 99 ∧
    0 < exactlyOne 99 ∧ exactlyOne 100 = 0 ∧
    productCounts 100 * 2 < productCounts 0 := by decide

theorem broken (T : Type) (i : T) (j : T) (ne : i ≠ j) :
    ¬combine (fun q : Event T => ∃ w, q w) := by
  intro h
  obtain ⟨_,a,b⟩ := h (fun x => x = i) (fun x => x = j) ⟨_,rfl⟩ ⟨_,rfl⟩
  exact ne (a.symm.trans b)

end Comparison

end Philosophy.Arguments.Lottery
end
