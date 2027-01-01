module

public import Philosophy.Arguments.Liar.Reconstruction

/-!
# Priest — The Liar and dialetheism

Local material detachment and a valid conclusion from the original premises have different
requirements.
-/

@[expose] public section
namespace Philosophy.Arguments.Liar

namespace Comparison
open Reconstruction
inductive Name where
  | liar | curry | truth | echo
open Name
abbrev F := Formula Bool Name
def bank : Graph Bool Name
  | .liar => .flip (.truth .liar)
  | .curry => mat (.truth .curry) (.fact false)
  | .truth => mat (.truth .truth) (.fact true)
  | .echo => .truth .echo
abbrev V := Table Name
abbrev model := LP id bank
abbrev val : V → F → Value := Reconstruction.read (id : Bool → Bool)
abbrev C : F := .truth .curry
abbrev E : F := .truth .echo
abbrev L : F := .truth .liar
abbrev B : F := .fact false

def world (x : Value) : V
  | .liar | .curry => glut
  | .truth => pos
  | .echo => x

theorem worlds (x : Value) (h : Complete x) : model (world x) := by
  constructor
  · intro n
    cases n <;> simp [step,Reconstruction.read,bank,world,mat,inv,join,glut,pos,neg]
  intro n
  cases n <;> first | exact h | exact .inl trivial

theorem facts {v : V} (h : model v) :
    val v L = glut ∧ val v C = glut ∧ val v (mat C B) = glut ∧
    val v (.truth .truth) = pos := by
  have e := h.1 .truth
  have t : v .truth = pos := by
    rw [← e]
    simp [step,bank,Reconstruction.read,mat,join,inv,pos]
  exact ⟨liar_lp id bank (i := .liar) h rfl,
    (material_failure id bank (i := .curry) (a := false) rfl rfl h).1,
    (h.1 .curry).trans (material_failure id bank (i := .curry) (a := false) rfl rfl h).1,t⟩

abbrev Test := Value → Prop
def weak (x : Value) := x.yes
def strict (x : Value) := ¬ x.no
def seq (s t : Test) (g : List F) (p : F) := ∀ v, model v →
  (∀ q ∈ g, s (val v q)) → t (val v p)
def det (s t : Test) (p : F) := ∀ q, seq s t [p,mat p q] q
def allMP (s t : Test) := ∀ p, det s t p
def atomMP (s t : Test) := ∀ a, det s t (.fact a)
def cut (s t : Test) (p : F) := ∀ g d q, seq s t g p → seq s t (p::d) q → seq s t (g++d) q
def combine (s t : Test) := ∀ p, cut s t p
def restricted (s t : Test) := ∀ p, (∀ v, model v → Consistent (val v p)) → cut s t p

theorem matching (s : Test) : combine s s := by
  intro p g d q h k v hv pr
  apply k v hv
  intro i hi
  rcases List.mem_cons.mp hi with rfl | a
  · exact h v hv fun j m => pr j (List.mem_append_left _ m)
  exact pr i (List.mem_append_right _ a)

theorem atom : atomMP weak weak := by
  intro a q v _ pre
  have f := pre (.fact a) (by simp)
  have t := pre (mat (.fact a) q) (by simp)
  cases a <;> simp_all [weak,Reconstruction.read,val,mat,inv,join,pos,neg]

theorem strict_mp : allMP strict strict := by
  intro p q v hv pre
  have f := pre p (by simp)
  have t := pre (mat p q) (by simp)
  have u := (complete_form id hv.2 p).resolve_right f
  exact fun n => t ⟨u,n⟩

theorem first :
    seq weak weak [] L ∧ ¬ seq weak weak [] B ∧ atomMP weak weak ∧
    ¬ allMP weak weak ∧ seq weak weak [] C ∧ ¬ seq weak weak [C] B ∧
    combine weak weak ∧ restricted weak weak := by
  have w := worlds glut (.inl trivial)
  refine ⟨fun v h _ => ?_,fun no => no _ w (by simp),atom,fun d => ?_,
    fun v h _ => ?_,fun no => no _ w ?_,matching _,fun p _ => matching _ p⟩
  · rw [(facts h).1]; trivial
  · apply d C B _ w
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact trivial
    exact Or.inl trivial
  · rw [(facts h).2.1]; trivial
  intro q h
  obtain rfl : q = C := by simpa using h
  exact trivial

theorem second :
    ¬ seq strict strict [] L ∧ ¬ seq strict strict [] B ∧ atomMP strict strict ∧
    allMP strict strict ∧ ¬ seq strict strict [] C ∧ seq strict strict [C] B ∧
    combine strict strict ∧ restricted strict strict := by
  have w := worlds glut (.inl trivial)
  refine ⟨fun no => no _ w (by simp) trivial,fun no => no _ w (by simp) trivial,
    fun _ => strict_mp _,strict_mp,fun no => no _ w (by simp) trivial,?_,
    matching _,fun p _ => matching _ p⟩
  intro v h pr
  have := pr C (by simp)
  rw [(facts h).2.1] at this
  exact (this trivial).elim
theorem relax {g : List F} {p : F} (h : seq strict strict g p) : seq strict weak g p :=
  fun v hv pre => (complete_form id hv.2 p).resolve_right (h v hv pre)

theorem refine_cut (p : F)
    (h : ∀ v, model v → ∃ u, model u ∧ Less u v ∧ Consistent (val u p)) :
    cut strict weak p := by
  intro g d q a b v vm pre
  obtain ⟨u,hu,le,k⟩ := h v vm
  have pr : ∀ i ∈ g++d, strict (val u i) :=
    fun i m n => pre i m ((monotone id le i).2 n)
  have yes := a u hu (fun j m => pr j (List.mem_append_left _ m))
  apply (monotone id le q).1
  apply b u hu
  intro i hi
  rcases List.mem_cons.mp hi with rfl | m
  · exact fun n => k ⟨yes,n⟩
  exact pr _ (List.mem_append_right _ m)

theorem third :
    seq strict weak [] L ∧ ¬ seq strict weak [] B ∧ atomMP strict weak ∧
    allMP strict weak ∧ seq strict weak [] C ∧ seq strict weak [C] B ∧
    ¬ combine strict weak ∧ restricted strict weak := by
  have w := worlds glut (.inl trivial)
  have c : seq strict weak [] C := by
    intro v h _
    rw [(facts h).2.1]
    trivial
  have no : ¬ seq strict weak [] B := fun bad => bad _ w (by simp)
  have last := relax second.2.2.2.2.2.1
  have mp : allMP strict weak := fun p q => relax (strict_mp p q)
  refine ⟨?_,no,fun _ => mp _,mp,c,last,fun h => no (h C [] [] B c last),?_⟩
  · intro v h _
    rw [(facts h).1]; trivial
  exact fun p h => refine_cut p fun v hv =>
    ⟨v,hv,fun _ => ⟨id,id⟩,h v hv⟩

theorem single (v : V) (h : model v) : v = world (v .echo) := by
  obtain ⟨l,c,_,t⟩ := facts h
  funext n
  cases n
  · exact l
  · exact c
  · exact t
  rfl

def sample (b : Bool) := if b then pos else neg
def record (b : Bool) : F := if b then E else .flip E

theorem samples (b : Bool) :
    model (world (sample b)) ∧ strict (val (world (sample b)) (record b)) ∧
    (∀ v, model v → strict (val v (record b)) → v = world (sample b)) := by
  refine ⟨worlds _ ?_,?_,?_⟩
  · cases b <;> simp [sample,Complete,pos,neg]
  · cases b <;> simp [sample,strict,val,record,E,Reconstruction.read,world,pos,neg,inv]
  intro v h s
  have c := h.2 .echo
  refine (single v h).trans (congrArg world (equal ?_ ?_)) <;>
    cases b <;> simp [strict,val,record,E,Reconstruction.read,inv,sample,pos,neg,Complete] at * <;> grind

theorem boundary (p : F) :
    cut strict weak p ↔ ∀ b, Consistent (val (world (sample b)) p) := by
  constructor
  · intro cp b bad
    obtain ⟨w,s,uniq⟩ := samples b
    have firstLeg : seq strict weak [record b] p := by
      intro v hv pre
      rw [uniq v hv (pre _ (by simp))]
      exact bad.1
    have secondLeg : seq strict weak [p, record b] B := by
      intro v hv pre
      have k := pre p (by simp)
      rw [uniq v hv (pre _ (by simp))] at k
      exact (k bad.2).elim
    apply cp [record b] [record b] B firstLeg secondLeg _ w
    simpa using s
  intro ok
  apply refine_cut
  intro v hv
  obtain ⟨b,le⟩ : ∃ b, Below (sample b) (v .echo) := by
    rcases hv.2 .echo with a | a
    · exact ⟨true,fun _ => a,False.elim⟩
    exact ⟨false,False.elim,fun _ => a⟩
  refine ⟨_,(samples b).1,?_,ok b⟩
  rw [single v hv]
  intro n
  cases n <;> first | exact le | exact ⟨id,id⟩

theorem echo_test :
    cut strict weak E ∧ (∃ v, model v ∧ val v E = glut) ∧
    ¬ cut strict weak C ∧ cut strict weak (.truth .truth) := by
  refine ⟨(boundary _).mpr ?_,⟨world glut,worlds _ (.inl trivial),rfl⟩,
    fun h => (boundary C).mp h true ⟨trivial,trivial⟩,(boundary _).mpr ?_⟩
  · intro b; cases b <;> simp [val,Reconstruction.read,sample,world,Consistent,pos,neg]
  intro b
  exact fun k => k.2
theorem live :
    ∃ p, seq strict weak [] p ∧ seq strict weak [p] E ∧
      (∃ v, model v ∧ strict (val v p)) ∧ ¬ seq strict weak [] E ∧ ¬ cut strict weak p := by
  let p := Formula.either C E
  have a : seq strict weak [] p := fun v h pr => Or.inl (third.2.2.2.2.1 v h pr)
  have b : seq strict weak [p] E := by
    intro v h pr
    have n : (val v C).no := by rw [(facts h).2.1]; trivial
    exact (complete_form id h.2 E).resolve_right (fun m => pr p (by simp) ⟨n,m⟩)
  have bad : ¬ seq strict weak [] E := fun h => h _ (samples false).1 (by simp)
  exact ⟨p,a,b,⟨_,(samples true).1,fun m => m.2⟩,bad,fun h => bad (h [] [] E a b)⟩
end Comparison

end Philosophy.Arguments.Liar
end
