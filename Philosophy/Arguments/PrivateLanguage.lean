module

public import Philosophy.Arguments.PrivateLanguage.Readings
public import Philosophy.Arguments.PrivateLanguage.Comparison

/-!
# Wittgenstein — Private language

Require agreement over compatible readings of the instruction as well as candidate uses of the
mark.
-/

@[expose] public section
namespace Philosophy.Arguments.PrivateLanguage

namespace Revision
open Comparison

def taught (scope : Rule → Prop) (schemes : List Episode → Prop) (f : Rule) :=
  ∃ xs, schemes xs ∧ fits scope xs f
def settles (scope : Rule → Prop) (schemes : List Episode → Prop) (x : Episode) (p : Prop) :=
  (∃ f, taught scope schemes f) ∧ ∀ f, taught scope schemes f → (f x ↔ p)

theorem old :
    says single [C] B True ∧ ¬says both [C] B True ∧
      ¬says anyRule [C] B True ∧ fits both [C] full := by
  exact ⟨Comparison.learn.1,Comparison.cases_test.2.2.2.2.1,
    Comparison.cases_test.2.2.2.1.1,by simp [fits,both,full,A,C]⟩

theorem returns (s : Rule → Prop) (xs : List Episode) (x : Episode) (p : Prop) :
    settles s (· = xs) x p ↔ says s xs x p := by
  simp [settles,taught,says]

def chart (extra : Bool) (xs : List Episode) :=
  xs = [C] ∨ extra = true ∧ xs = [D]

theorem test (b : Bool) : settles single (chart b) B True ↔ b = false := by
  cases b
  · have e : chart false = (· = [C]) := by funext xs; simp [chart]
    rw [e,returns]
    exact iff_of_true old.1 rfl
  have g : taught single (chart true) snd :=
    ⟨[D],.inr ⟨rfl,rfl⟩,by simp [fits,single,snd,A,D]⟩
  exact iff_of_false (fun t => Bool.noConfusion (show true = false from
    (t.2 snd g).mpr trivial)) (by decide)

theorem no_negative (b : Bool) :
    (∃ f, taught single (chart b) f) ∧ ¬ settles single (chart b) B False := by
  have k : taught single (chart b) fst :=
    ⟨[C],.inl rfl,by simp [fits,single,fst,A,C]⟩
  exact ⟨⟨_,k⟩,fun h => (h.2 _ k).mp rfl⟩

theorem decisive (schemes : List Episode → Prop) (viable : ∃ f, taught single schemes f) :
    settles single schemes B True ↔ ∀ xs, schemes xs → ∃ x ∈ xs, snd x := by
  constructor
  · intro h xs k
    apply Classical.byContradiction
    intro n
    have d : taught single schemes snd :=
      ⟨xs,k,Or.inr rfl,rfl,fun x t u => n ⟨x,t,u⟩⟩
    exact Bool.noConfusion (show true = false from (h.2 _ d).mpr trivial)
  intro all
  refine ⟨viable,?_⟩
  rintro f ⟨xs,k,(rfl|rfl),_,g⟩
  · exact iff_of_true rfl trivial
  obtain ⟨x,t,u⟩ := all _ k
  exact (g x t u).elim

def links (shared : Bool) (xs : List Episode) :=
  xs = [C,D] ∨ xs = [D,C] ∨ (shared = false ∧ (xs = [C,C] ∨ xs = [D,D]))

theorem pair_test (b : Bool) :
    settles single (links b) B True ↔ b = true := by
  have sat : ∃ f, taught single (links b) f :=
    ⟨fst,[C,D],.inl rfl,by simp [fits,single,fst,A,C,D]⟩
  rw [decisive _ sat]
  constructor
  · intro h
    cases b
    · have k := h [D,D] (.inr (.inr ⟨rfl,.inr rfl⟩))
      simp [snd,D,A] at k
    rfl
  rintro rfl xs (rfl|rfl|⟨e,_⟩)
  · exact ⟨C,by simp,rfl⟩
  · exact ⟨C,by simp,rfl⟩
  cases e

end Revision

end Philosophy.Arguments.PrivateLanguage
end
