module

public import Philosophy.Arguments.Inscrutability.Reconstruction

/-!
# Quine — Inscrutability of reference

Is this manual still a candidate for best interpretation?
-/

@[expose] public section
namespace Philosophy.Arguments.Inscrutability

namespace Comparison

open Reconstruction

structure Grade where
  noun : Rat
  same : Rat

def dominates (a b : Grade) :=
  b.noun ≤ a.noun ∧ b.same ≤ a.same ∧ (b.noun < a.noun ∨ b.same < a.same)

def total (m : Rat) (a : Grade) := m*a.noun + a.same
def efficient (x : Grade) (others : List Grade) :=
  ∀ a ∈ others, ¬dominates a x
def maximal (m : Rat) (x : Grade) (others : List Grade) :=
  ∀ a ∈ others, total m a ≤ total m x
def supported (x : Grade) (others : List Grade) :=
  ∃ m, 0 < m ∧ maximal m x others

theorem necessary (x : Grade) (l : List Grade) :
    supported x l → efficient x l := by
  rintro ⟨m,h,e⟩ a ha ⟨n,k,better⟩
  have b := e a ha
  unfold total at b
  rcases better with i|j
  · have z := Rat.mul_lt_mul_of_pos_left i h
    grind
  · have z := Rat.mul_le_mul_of_nonneg_left n (Rat.le_of_lt h)
    grind

def rising (f : Rat → Rat) := ∀ a b, a < b → f a < f b

def ordinal (x : Grade) (l : List Grade) :=
  ∃ f g : Rat → Rat, rising f ∧ rising g ∧
    ∀ a ∈ l, f a.noun + g a.same ≤ f x.noun + g x.same

def boost (c d n : Rat) := if n < c then n else n+d

theorem order_preserved (c d : Rat) (h : 0 ≤ d) : rising (boost c d) := by
  intro a b e
  unfold boost
  split <;> split <;> grind

theorem bound (x : Grade) (l : List Grade) :
    ∃ b : Rat, 0 ≤ b ∧ ∀ a ∈ l, a.noun + a.same ≤ x.noun + x.same + b := by
  induction l with
  | nil => exact ⟨0,by decide,by simp⟩
  | cons a l ih =>
    obtain ⟨b,h,e⟩ := ih
    by_cases sufficient : a.noun + a.same ≤ x.noun + x.same + b
    · exact ⟨b,h,by simp [sufficient]; exact e⟩
    refine ⟨a.noun+a.same-(x.noun+x.same),by grind,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|i
    · grind
    · have := e y i
      grind

theorem representation (x : Grade) (l : List Grade) :
    ordinal x l ↔ efficient x l := by
  constructor
  · rintro ⟨f,g,h,k,t⟩ a ha ⟨n,s,e⟩
    have := t a ha
    have hn := h x.noun a.noun
    have hs := k x.same a.same
    by_cases x1 : x.noun = a.noun <;> by_cases x2 : x.same = a.same <;> grind
  · intro e
    obtain ⟨b,h,t⟩ := bound x l
    refine ⟨_,_,order_preserved x.noun b h,order_preserved x.same b h,?_⟩
    intro a ha
    have := t a ha
    have y := e a ha
    unfold dominates at y
    unfold boost
    grind

abbrev Ranking := Grade → List Grade → Prop
def openRank : Ranking := fun _ _ => True
def keep (r : Ranking) (m : Manual Part) (x : Grade) (l : List Grade) :=
  Agrees owner rabbit m ∧ r x l

theorem literal (r : Ranking) (x : Grade) (l : List Grade) :
    ¬keep r literalParts x l := by
  intro h
  exact rabbit_test.2.2.1 ((h.1 gestures question).mpr rabbit_test.2.1)

theorem group (x : Grade) :
    keep openRank groupedParts x [x] ∧ keep supported groupedParts x [x] ∧
    keep ordinal groupedParts x [x] := by
  have h : supported x [x] := ⟨1,by decide,by simp [maximal]⟩
  exact ⟨⟨rabbit_test.1,trivial⟩,⟨rabbit_test.1,h⟩,
    ⟨rabbit_test.1,(representation _ _).mpr (necessary _ _ h)⟩⟩

def candidate (x : Grade) (l : List Grade) (a b : Prop) :=
  keep openRank groupedParts x l ∧
    (keep supported groupedParts x l ↔ a) ∧ (keep ordinal groupedParts x l ↔ b)

theorem noun :
    candidate ⟨1,2⟩ [⟨3,2⟩] False False := by
  have n : ¬ efficient ⟨1,2⟩ [⟨3,2⟩] := by
    intro h
    apply h _ (List.mem_singleton_self _)
    unfold dominates
    decide +kernel
  exact ⟨⟨rabbit_test.1,trivial⟩, iff_false_intro fun h => n (necessary _ _ h.2),
    iff_false_intro fun h => n ((representation _ _).mp h.2)⟩

theorem yes (x : Grade) (l : List Grade) (h : supported x l) :
    candidate x l True True :=
  ⟨⟨rabbit_test.1,trivial⟩,iff_true_intro ⟨rabbit_test.1,h⟩,
    iff_true_intro ⟨rabbit_test.1,(representation _ _).mpr (necessary _ _ h)⟩⟩

theorem trade : candidate ⟨1,2⟩ [⟨3,1⟩] True True := by
  apply yes
  refine ⟨1/4,by decide +kernel,?_⟩
  simp only [maximal,List.mem_singleton,forall_eq,total]
  decide +kernel

def extremes : List Grade := [⟨0,4⟩,⟨4,0⟩]

theorem line : candidate ⟨2,2⟩ extremes True True := by
  apply yes
  refine ⟨1,by decide,?_⟩
  simp only [maximal,extremes,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,total]
  decide +kernel

theorem middle : candidate ⟨1,1⟩ extremes False True := by
  refine ⟨⟨rabbit_test.1,trivial⟩,iff_false_intro ?_,
    iff_true_intro ⟨rabbit_test.1,(representation _ _).mpr ?_⟩⟩
  · rintro ⟨_,m,_,h⟩
    have a := h ⟨0,4⟩ (by simp [extremes])
    have b := h ⟨4,0⟩ (by simp [extremes])
    simp [total] at a b
    grind
  · intro x hx
    simp [extremes] at hx
    rcases hx with rfl|rfl <;> unfold dominates <;> decide +kernel

theorem internal :
    (∀ i j : Nat, eval groupedParts gestures (.kind i j) ∧
      eval rabbit (owner ∘ gestures) (.kind i j)) ∧
    candidate ⟨1,2⟩ [⟨3,2⟩] False False :=
  ⟨fun _ _ => ⟨trivial,trivial⟩,noun⟩

theorem mirror (m : Manual Bool) (e : m.same = Eq) (x : Grade) :
    (∀ ρ p, eval (reinterpret (back Bool.not) m Eq) (proxy Bool.not ∘ ρ) p ↔ eval m ρ p) ∧
    openRank x [x] ∧ supported x [x] ∧ ordinal x [x] := by
  have t := group x
  refine ⟨proxy_agreement _ ?_ _ e,t.1.2,t.2.1.2,t.2.2.2⟩
  intro a b h
  cases a <;> cases b <;> simp_all

def wins (f g : Rat → Rat) (x y : Grade) :=
  f y.noun + g y.same ≤ f x.noun + g x.same

theorem joint :
    candidate ⟨1,2⟩ [⟨3,1⟩] True True ∧
    candidate ⟨3,1⟩ [⟨1,3⟩] True True ∧
    ¬∃ f g : Rat → Rat, rising f ∧ rising g ∧
      wins f g ⟨1,2⟩ ⟨3,1⟩ ∧ wins f g ⟨3,1⟩ ⟨1,3⟩ := by
  refine ⟨trade,yes _ _ ⟨2,by decide,?_⟩,?_⟩
  · simp only [maximal,List.mem_singleton,forall_eq,total]
    decide +kernel
  · rintro ⟨f,g,_,h,a,b⟩
    have k := h 2 3 (by decide)
    simp [wins] at a b
    grind

end Comparison

end Philosophy.Arguments.Inscrutability
end
