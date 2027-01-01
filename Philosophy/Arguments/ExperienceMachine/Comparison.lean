module

public import Philosophy.Arguments.ExperienceMachine.Reconstruction

/-!
# Nozick — The experience machine

Which responses force a stable preference for actual writing or demonstrate choosing it under
both descriptions?
-/

@[expose] public section
namespace Philosophy.Arguments.ExperienceMachine

namespace Comparison

open Reconstruction
inductive Model | clear | inertia | framing
open Model
structure Choice where
  gap : Int
  keepReal : Int
  keepSim : Int
  wording : Int
def licensed (m : Model) (different : Bool) (x : Choice) :=
  0 ≤ x.keepReal ∧ 0 ≤ x.keepSim ∧
  (m = clear → x.keepReal = 0 ∧ x.keepSim = 0) ∧
  (m ≠ framing ∨ different = false → x.wording = 0)
def first (x : Choice) := x.gap + x.keepReal
def next (x : Choice) := x.gap - x.keepSim + x.wording
def sticks (x : Choice) := 0 < first x ∧ next x < 0

theorem direct : ∀ x, licensed clear false x → 0 < first x → 0 < x.gap := by
  intro x h
  unfold first
  rw [(h.2.2.1 rfl).1]
  omega
theorem switch (m : Model) (x : Choice) (h : licensed m false x) (yes : 0 < next x) :
    0 < x.gap := by
  unfold next at yes
  rw [h.2.2.2 (.inr rfl)] at yes
  have := h.2.1
  omega
theorem clean (m : Model) :
    ∃ x, licensed m false x ∧ 0 < first x ∧ 0 < next x :=
  ⟨⟨1,0,0,0⟩,⟨by decide,by decide,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩,
    by decide +revert,by decide +revert⟩
theorem clash : ¬ ∃ x, licensed clear false x ∧ sticks x := by
  rintro ⟨x,h,p,q⟩
  have := direct _ h p
  unfold next at q
  rw [h.2.2.2 (.inr rfl),(h.2.2.1 rfl).2] at q
  omega
theorem concealed (m : Model) (ne : m ≠ clear) :
    ∀ d : Int, ∃ x, licensed m false x ∧ sticks x ∧ x.gap = d := by
  intro d
  refine ⟨⟨d,max d (-d) + 1,max d (-d) + 1,0⟩,?_,?_,rfl⟩
  · simp [licensed,ne]; omega
  simp [sticks,first,next]; omega
theorem bias (m : Model) (ne : m ≠ clear) :
    (∃ x, licensed m false x ∧ 0 < first x ∧ ¬0 < x.gap) ∧
    (∃ x, licensed m false x ∧ sticks x ∧ x.gap ≠ 0) := by
  obtain ⟨a,h,p,q⟩ := concealed m ne 0
  obtain ⟨b,k,r,s⟩ := concealed m ne 1
  exact ⟨⟨a,h,p.1,by omega⟩,⟨b,k,r,by omega⟩⟩

theorem welfare {L F : Type} (v : Outlook L) (t : L → F) {r s : L}
    (h : Strict v r s) (e : t r = t s) : ¬ ExperienceOnly v t := duplicate v t e h
theorem possible_welfare :
    ∃ v : Outlook Int, Strict v 1 0 ∧ (fun _ : Int => ()) 1 = (fun _ : Int => ()) 0 :=
  ⟨byScore id,(score_strict _ _ _).mpr (by decide),rfl⟩
theorem quality :
    ∃ t : Int → Int, ∃ v : Outlook Int, t 0 < t 1 ∧ Strict v 1 0 ∧ ExperienceOnly v t :=
  ⟨id,byScore id,by decide,(score_strict _ _ _).mpr (by decide),
    fun a b => b ≤ a,fun _ _ => Iff.rfl⟩

def says (b : Bool) (n : Int) := if b then 0 < n else n < 0
def cell (m : Model) (u v : Bool) :=
  ∃ x, licensed m true x ∧ says u (first x) ∧ says v (next x)
theorem cell_law (m : Model) (u v : Bool) :
    cell m u v ↔ (m = clear → u = v) ∧ (m = inertia → v = true → u = true) := by
  constructor
  · rintro ⟨x,l,a,b⟩
    cases u <;> cases v <;> cases m <;>
      simp [licensed,says,first,next] at * <;> omega
  · intro h
    cases u <;> cases v
    · exact ⟨⟨-1,0,0,0⟩,by simp [licensed,says,first,next]⟩
    · refine ⟨⟨-1,0,0,2⟩,?_⟩
      cases m <;> simp [licensed,says,first,next] at *
    · refine ⟨⟨0,1,1,0⟩,?_⟩
      cases m <;> simp [licensed,says,first,next] at *
    · exact ⟨⟨1,0,0,0⟩,by simp [licensed,says,first,next]⟩

def panel (m : Model) (n a b k : Nat) :=
  ∃ i j d : Nat, k+i+j+d=n ∧ k+i=a ∧ k+j=b ∧
   (0 < k → cell m true true) ∧ (0 < i → cell m true false) ∧
   (0 < j → cell m false true) ∧ (0 < d → cell m false false)
theorem bounds (m : Model) (n a b k : Nat) :
    panel m n a b k ↔ k ≤ a ∧ k ≤ b ∧ a+b ≤ n+k ∧
      (m = clear → a=k) ∧ (m ≠ framing → b=k) := by
  simp only [panel,cell_law]
  constructor
  · rintro ⟨i,j,d,t,r,s,_,u,v,_⟩
    cases m <;> simp at * <;> omega
  · intro h
    refine ⟨a-k,b-k,n+k-(a+b),?_⟩
    cases m <;> simp at * <;> omega

theorem count_clash : ¬∃ k, panel clear 5 4 3 k := by simp [bounds]; omega
theorem nesting : panel inertia 5 4 3 3 ∧ ∀ k, panel inertia 5 4 3 k → 5 < 2*k := by
  simp [bounds]; omega
theorem cross : panel framing 5 4 3 2 ∧ ¬ 5 < 2*2 := by simp [bounds]
theorem large (m : Model) : panel m 5 4 4 4 ∧ ∀ k, panel m 5 4 4 k → 5 < 2*k := by
  simp [bounds]; omega
def observed (side : Bool) (who : Nat × Bool) := who.2 = side ∧ who.1 < 5
def realVote (side : Bool) (who : Nat × Bool) := observed side who ∧ who.1 < 4
theorem separate (m : Model) :
    (∀ f, (∀ i, observed f (i,f) ↔ i < 5) ∧
      (∀ i, realVote f (i,f) ↔ i < 4) ∧
      ∀ i, i < 5 → cell m (decide (i<4)) (decide (i<4))) ∧
    ¬∃ w, realVote true w ∧ realVote false w := by
  constructor
  · intro f
    simp [realVote,observed,cell_law]
    omega
  rintro ⟨w,⟨⟨e,_⟩,_⟩,⟨⟨f,_⟩,_⟩⟩
  cases e.symm.trans f

def costs (d a b w : Int) : Choice := ⟨d,a,b,w⟩
theorem price (a b w : Int) :
    (∃ d, first (costs d a b w) < 0 ∧ 0 < next (costs d a b w)) ↔
    a+b+2 ≤ w := by
  simp only [first,next,costs]
  exact ⟨by rintro ⟨d,h,k⟩; omega,fun _ => ⟨-a-1,by omega⟩⟩
theorem protected_vote :
    (∃ d, licensed framing true (costs d 1 2 3) ∧ 0 < next (costs d 1 2 3)) ∧
    ¬∃ d, first (costs d 1 2 3) < 0 ∧ 0 < next (costs d 1 2 3) := by
  exact ⟨⟨0,by simp [licensed,costs,next]⟩,by rw [price]; decide⟩

end Comparison

end Philosophy.Arguments.ExperienceMachine
end
