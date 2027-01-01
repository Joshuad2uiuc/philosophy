module

public import Philosophy.Arguments.Liar.Readings
public import Philosophy.Arguments.Liar.Comparison

/-!
# Priest — The Liar and dialetheism

Allow mixed reuse through formulas consistent at each surviving classical setting of E.
-/

@[expose] public section
namespace Philosophy.Arguments.Liar

namespace Revision
open Comparison

open Reconstruction
abbrev pivot : F := .either C E
def supports (g : List F) (v : V) := ∀ x ∈ g, strict (val v x)
def reuse (g : List F) (p : F) := ∀ a d q,
    seq strict weak (g++a) p → seq strict weak (g++p::d) q →
    seq strict weak (g++(a++d)) q

theorem inherited :
    cut weak weak pivot ∧ ¬cut strict weak pivot :=
  ⟨matching _ pivot, fun h => (boundary _).mp h false ⟨.inl trivial,trivial,trivial⟩⟩

theorem original (p : F) : reuse [] p ↔ cut strict weak p := by
  simp [reuse,cut]
theorem criterion (g : List F) (p : F) :
    reuse g p ↔ ∀ b, supports g (world (sample b)) →
      Consistent (val (world (sample b)) p) := by
  constructor
  · intro c b s bad
    obtain ⟨w,r,u⟩ := samples b
    have left : seq strict weak (g++[record b]) p := by
      intro v m pre
      rw [u v m (pre _ (by simp))]
      exact bad.1
    have right : seq strict weak (g++p::[record b]) B := by
      intro v m pre
      have k := pre p (by simp)
      rw [u v m (pre _ (by simp))] at k
      exact (k bad.2).elim
    apply c _ _ _ left right _ w
    intro x h
    rcases List.mem_append.mp h with i|i
    · exact s x i
    obtain rfl : x = record b := by simpa using i
    exact r
  intro ok a d q left right v m prem
  obtain ⟨b,le⟩ : ∃ b, Below (sample b) (v .echo) := by
    rcases m.2 .echo with h | h
    · exact ⟨true,fun _ => h,False.elim⟩
    exact ⟨false,False.elim,fun _ => h⟩
  have small : Less (world (sample b)) v := by
    have e := single v m
    conv => rhs; rw [e]
    intro n
    cases n <;> first | exact le | exact ⟨id,id⟩
  have pr : supports (g++(a++d)) (world (sample b)) :=
    fun x i h => prem x i ((monotone id small x).2 h)
  have safe := ok b (fun x i => pr x (List.mem_append_left _ i))
  have w := (samples b).1
  have l := left _ w (fun x i => pr x (by simp at i ⊢; grind))
  apply (monotone id small q).1
  apply right _ w
  intro x i
  simp at i
  rcases i with h|rfl|h
  · exact pr _ (by simp [h])
  · exact fun n => safe ⟨l,n⟩
  exact pr _ (by simp [h])

theorem single_fact (b : Bool) : reuse [record b] pivot ↔ b = true := by
  rw [criterion]
  cases b <;> simp [supports,Bool.forall_bool,record,sample,E,
    val,Reconstruction.read,world,Consistent,join,inv,pos,neg,glut,strict]
theorem possible (b : Bool) :
    model (world (sample b)) ∧ supports [record b] (world (sample b)) :=
  ⟨(samples b).1,fun x h => by obtain rfl : x = record b := by simpa using h
                               exact (samples b).2.1⟩
theorem nonvacuous :
    (∃ v, model v ∧ strict (val v pivot)) ∧
    (∃ v, model v ∧ weak (val v pivot) ∧ ¬strict (val v pivot)) ∧
    ¬reuse [] pivot := by
  exact ⟨⟨_,(samples true).1,fun h => h.2⟩,
   ⟨_,(samples false).1,.inl trivial,fun h => h ⟨trivial,trivial⟩⟩,
   fun h => inherited.2 ((original _).mp h)⟩
theorem collapse :
    ¬ (∃ v, model v ∧ supports [C] v) ∧ ∀ p, reuse [C] p := by
  have n : ¬∃ v, model v ∧ supports [C] v := by
    rintro ⟨v,h,w⟩
    have e := w C (by simp)
    rw [(facts h).2.1] at e
    exact e trivial
  exact ⟨n,fun p => (criterion _ _).mpr fun b s => (n ⟨_,(samples b).1,s⟩).elim⟩

theorem live_failure :
    seq strict weak [] pivot ∧ seq strict weak [pivot] E ∧
    ¬seq strict weak [] E ∧ (∃ v, model v ∧ supports [pivot] v) := by
  refine ⟨?_,?_,?_,_,(samples true).1,?_⟩
  · intro v h _
    have e := (facts h).2.1
    change (val v C).yes ∨ _
    exact Or.inl (e.symm ▸ (show glut.yes from trivial))
  · intro v h k
    have n := k pivot (by simp)
    have e := (facts h).2.1
    exact (complete_form id h.2 E).resolve_right
      (fun r => n ⟨(by change (val v C).no; rw [e]; trivial),r⟩)
  · exact fun d => d _ (samples false).1 (by simp)
  · intro x i
    obtain rfl : x = pivot := by simpa using i
    exact fun k => k.2

def now (g : List F) (p : F) :=
  ∀ q, seq strict weak g p → seq strict weak (g++[p]) q → seq strict weak g q

theorem no_added (b : Bool) : now [record b] pivot ↔ b = true := by
  cases b
  · refine ⟨fun h => False.elim ?_,fun h => by contradiction⟩
    apply h B _ _ _ (samples false).1 (possible false).2
    · intro v m _
      change (val v C).yes ∨ _
      rw [(facts m).2.1]
      exact .inl trivial
    · intro v m s
      have k := s pivot (by simp)
      rw [(samples false).2.2 v m (s _ (by simp))] at k
      exact (k ⟨trivial,trivial⟩).elim
  exact ⟨fun _ => rfl, fun e q l r => (single_fact true).mpr e [] [] q l r⟩

abbrev conjunction : F := .flip (.either (.flip C) (.flip E))
theorem narrower : now [] conjunction ∧ ¬reuse [] conjunction ∧
    ¬seq strict weak [] conjunction := by
  have n : ¬seq strict weak [] conjunction :=
    fun h => (h _ (samples false).1 (by simp)).2
  exact ⟨fun _ h _ => (n h).elim,
    fun h => (criterion [] conjunction).mp h true (by simp [supports])
      ⟨⟨trivial,trivial⟩,.inl trivial⟩,n⟩
end Revision

end Philosophy.Arguments.Liar
end
