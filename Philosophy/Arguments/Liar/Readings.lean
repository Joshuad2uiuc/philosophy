module

public import Philosophy.Arguments.Liar.Reconstruction

/-!
# Priest — The Liar and dialetheism

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Liar

/-!
## Alternative premises

Does banning the literal Curry sentence prevent a chosen false fact from being proved?
-/

namespace Alternatives
open Reconstruction
inductive Name where | liar | alias | clause
open Name

def net (linked : Bool) : Graph Bool Name
  | liar => .flip (.truth liar)
  | alias => .truth (if linked then clause else alias)
  | clause => mat (.truth alias) (.fact false)

theorem indirect :
    (∀ i q, net true i ≠ mat (.truth i) q) ∧ Deriv (net true) true [] (.fact false) := by
  constructor
  · intro i q h
    cases i <;> simp [net, mat] at h
  · have a : Deriv (net true) true [.truth alias] (.truth alias) :=
      .hyp (List.mem_cons_self ..)
    have c : Deriv (net true) true [.truth alias] (.truth clause) := .unpack a
    have rule : Deriv (net true) true [] (mat (.truth alias) (.fact false)) :=
      .introMat (.detach rfl a (.unpack c))
    have y : Deriv (net true) true [] (.truth clause) := .pack rule
    have x : Deriv (net true) true [] (.truth alias) := .pack y
    exact .detach rfl x rule

theorem weak (linked : Bool) :
    (∃ v, LP id (net linked) v ∧ v liar = glut) ∧
    ¬ Deriv (net linked) false [] (.fact false) := by
  have h := (existence (id : Bool → Bool) (net linked)).2
  exact ⟨⟨_,h,liar_lp id _ h rfl⟩,fun t =>
    (show ¬(read id (hi id (net linked)) (.fact false)).yes from by simp [Reconstruction.read,Reconstruction.neg])
      (sound_without_detach id _ h t (by simp))⟩

-- This tracks the proof rules, without interpreting the outer negation as LP.
def safe (b : Bool) : Formula Bool Name → Prop
  | .fact a => b = true ∧ a = false
  | .truth alias => b = true
  | .truth _ => True
  | .flip _ => True
  | .both p q => safe b p ∧ safe b q
  | .either (.flip p) q => safe b p → safe b q
  | .either _ _ => True

theorem preserved {b : Bool} {Γ : List (Formula Bool Name)} {p : Formula Bool Name}
    (d : Deriv (net b) true Γ p) (env : ∀ q ∈ Γ, safe b q) : safe b p := by
  have trans (i : Name) : safe b (net b i) ↔ safe b (.truth i) := by
    cases i <;> cases b <;> simp [net, safe, mat]
  induction d with
  | hyp h => exact env _ h
  | @pack _ i _ ih => exact (trans i).mp (ih env)
  | @unpack _ i _ ih => exact (trans i).mpr (ih env)
  | pair _ _ l r => exact ⟨l env,r env⟩
  | left _ ih => exact (ih env).1
  | right _ ih => exact (ih env).2
  | introMat _ ih =>
    intro hp
    apply ih
    intro q h
    rcases List.mem_cons.mp h with rfl | old
    · exact hp
    · exact env _ old
  | detach _ _ _ a f => exact f env (a env)

theorem boundary (b a : Bool) :
    Deriv (net b) true [] (.fact a) ↔ b = true ∧ a = false := by
  constructor
  · exact fun h => preserved h (by simp)
  · rintro ⟨rfl,rfl⟩
    exact indirect.2

end Alternatives

/-!
## Boundary case

Can a report that the Liar lacks truth be asserted as its own internal negation?
-/

namespace Boundary
open Reconstruction

def importReport (v : Value) := ¬v.yes → (inv v).yes
def precise (v : Value) := (inv v).yes ↔ ¬v.yes

theorem bridges (v : Value) :
    (importReport v ↔ Complete v) ∧
    (precise v ↔ Complete v ∧ Consistent v) := by
  have b : importReport v ↔ Complete v :=
    ⟨fun h => (Classical.em v.yes).imp_right h,
     fun h n => Or.resolve_left h n⟩
  exact ⟨b, ⟨fun h => ⟨b.mp h.mpr,fun ⟨y,n⟩ => h.mp n y⟩,
    fun ⟨c,k⟩ => ⟨fun n y => k ⟨y,n⟩, b.mpr c⟩⟩⟩

theorem controls : precise pos ∧ precise neg ∧ ¬ importReport gap ∧
    importReport glut ∧ ¬ precise glut :=
  ⟨⟨fun n => False.elim n,fun n => n trivial⟩,⟨fun _ => id,fun _ => trivial⟩,
    fun h => h id,fun _ => trivial,fun h => h.mp trivial trivial⟩

/-- True indexes the Liar. False affirms its own truth. -/
def script : Graph Bool Bool
  | true => .flip (.truth true)
  | false => .truth false
def state (v : Value) : Table Bool
  | true => gap
  | false => v

theorem typed (v : Value) (c : Consistent v) :
    K3 id script (state v) ∧ ¬ (state v true).yes ∧
    ¬ (read id (state v) (script true)).yes :=
  ⟨⟨fun i => by cases i <;> rfl,fun i => by
    cases i
    · exact c
    · exact fun h => h.1⟩,id,id⟩

theorem liar :
    ∀ x, ((∃ v, Fixed id script v ∧ v true = x) ∧ importReport x) ↔ x = glut := by
  intro x
  have t := four_valued_liar id script (i:=true) rfl x
  constructor
  · rintro ⟨h,k⟩
    rcases t.mp h with e | e
    · subst x
      exact False.elim (controls.2.2.1 k)
    · exact e
  · rintro rfl
    exact ⟨t.mpr (Or.inr rfl),controls.2.2.2.1⟩

theorem no_diagonal (x : Value) : ¬ (x.yes ↔ ¬ x.yes) := by
  intro h
  have n : ¬ x.yes := fun y => h.mp y y
  exact n (h.mpr n)

/-- Even an external report about a *different* name cannot be
    expressed uniformly across all consistent solutions of this script. -/
theorem no_reporter :
    ¬ ∃ p : Formula Bool Bool, ∀ v, K3 id script v →
       ((read id v p).yes ↔ ¬ (v false).yes) := by
  rintro ⟨p,h⟩
  have le : Less (state gap) (state pos) := by
    intro i
    cases i
    · exact ⟨fun _ => trivial,id⟩
    · exact ⟨id,id⟩
  have old := (h _ (typed gap (fun x => x.1)).1).mpr id
  have live := (monotone id le p).1 old
  exact (h _ (typed pos (fun x => x.2)).1).mp live trivial

theorem liar_alone :
    ∀ v, K3 id script v → ((read id v (.fact true)).yes ↔ ¬ (v true).yes) := by
  intro v k
  have h := (four_valued_liar id script (i:=true) rfl (v true)).mp ⟨v,k.1,rfl⟩
  rcases h with e | e
  · rw [e]
    exact ⟨fun _ => id,fun _ => trivial⟩
  · have c := k.2 true
    rw [e] at c
    exact False.elim (c ⟨trivial,trivial⟩)
end Boundary

/-!
## Related arguments

Can rational rejection license detachment without allowing the Liar or Curry to establish an
arbitrary falsehood?
-/

namespace Exchange

open Reconstruction
variable {A N : Type}

-- Externally supplied permissions to reject a disjunct under assumptions.
abbrev Permission (A N : Type) := List (Formula A N) → Formula A N → Prop
inductive WithR (d : Graph A N) (R : Permission A N) :
    List (Formula A N) → Formula A N → Prop where
| base {G p} : Deriv d false G p → WithR d R G p
| weak {G D p} : Deriv d false D p → (∀ q ∈ D, WithR d R G q) → WithR d R G p
| introMat {G p q} : WithR d R (p::G) q → WithR d R G (mat p q)
| drop {G p q} : R G p → WithR d R G (.either p q) → WithR d R G q

def holds (f : A → Bool) (v : Table N) (p : Formula A N) := (read f v p).yes
def safe (f : A → Bool) (v : Table N) (R : Permission A N) :=
  ∀ G p, R G p → (∀ q ∈ G, holds f v q) → ¬holds f v p

variable {d : Graph A N} {R : Permission A N}
  {G : List (Formula A N)} {p q : Formula A N}

theorem sound {f : A → Bool} {v : Table N} (hv : LP f d v)
    (guardOK : safe f v R) (h : WithR d R G p)
    (hy : ∀ q ∈ G, holds f v q) : holds f v p := by
  induction h with
  | base t => exact sound_without_detach f d hv t hy
  | weak t _ ih => exact sound_without_detach f d hv t (fun q hq => ih q hq hy)
  | @introMat G a b _ ih =>
    rcases complete_form f hv.2 a with y|n
    · right
      apply ih
      intro r hr
      rcases List.mem_cons.mp hr with hr|hr
      · exact hr.symm ▸ y
      · exact hy r hr
    · exact .inl n
  | drop r _ ih => exact (ih hy).resolve_left (guardOK _ _ r hy)

theorem detach (r : R G (.flip p)) (h : WithR d R G (mat p q)) :
    WithR d R G q := .drop r h

theorem curry_again {i : N} (name : d i = mat (.truth i) q)
    (confuse : ∀ Γ, WithR d R Γ (.truth i) → R Γ (.flip (.truth i))) :
    WithR d R [] q := by
  have start : Deriv d false [.truth i] (.truth i) := .hyp (List.mem_cons_self ..)
  have use := Deriv.unpack start
  rw [name] at use
  have h : WithR d R [] (mat (.truth i) q) :=
    .introMat (detach (confuse _ (.base start)) (.base use))
  have t : WithR d R [] (.truth i) := by
    apply WithR.weak (.pack (.hyp (List.mem_singleton_self (d i))))
    intro a ha
    rw [List.mem_singleton.mp ha,name]
    exact h
  exact detach (confuse _ t) h

theorem barrier (S : Permission Bool (Code Bool))
    (ok : ∀ v, LP id rich v → safe id v S) :
    ¬WithR rich S [] (.fact false) ∧
      (∀ p : Formula Bool (Code Bool), Deriv rich true [] p) := by
  obtain ⟨v,h,_,f⟩ := divide.1
  exact ⟨fun a => f (sound h (ok _ h) a (by simp)),divide.2.2⟩

def check (d : Graph A N) : Permission A N := fun Γ a =>
  ∀ f v, LP f d v → (∀ q ∈ Γ, holds f v q) → ¬holds f v a

theorem rich_case :
    (∃ v, LP id rich v ∧ v (.liar : Code Bool) = glut) ∧
    ¬WithR (rich (A := Bool)) (check rich) [] (.fact false) ∧
    ¬check (rich (A := Bool)) [] (.flip (.truth .liar)) := by
  obtain ⟨v,h,l,_⟩ := divide.1
  refine ⟨⟨v,h,l⟩,(barrier _ (fun v lp _ _ c => c _ v lp)).1,?_⟩
  intro g
  apply g id v h (by simp)
  change (v .liar).no
  rw [l]
  trivial

theorem ordinary (d : Graph Bool Unit) :
    WithR d (check d) [.fact true,mat (.fact true) (.fact false)] (.fact false) := by
  apply detach (p := .fact true)
  · intro f v _ hy
    have h := hy _ (List.mem_cons_self ..)
    cases e : f true
    · simp [holds,Reconstruction.read,e,neg] at h
    · simp [holds,Reconstruction.read,e,inv,pos]
  · exact .base (.hyp (by simp))

abbrev F := Formula Bool Unit
def repeatName : Graph Bool Unit := fun _ => .truth ()
def visible (s : Bool) (_ : Bool) := s
def val (s : Bool) : Table Unit := fun _ => if s then pos else glut
def supports (s : Bool) := holds (visible s) (val s)
def accepts (p : F) := ∀ s, supports s p
def evidence : Permission Bool Unit := fun Γ a =>
  ∀ s, (∀ q ∈ Γ, supports s q) → ¬supports s a
def atom : F := .truth ()
def target : F := .fact false
def clue : F := .fact true

theorem states (s : Bool) : LP (visible s) repeatName (val s) := by
  refine ⟨fun _ => rfl,fun _ => ?_⟩
  cases s <;> exact .inl trivial

theorem weak_loss : accepts atom ∧ accepts (mat atom target) ∧
    (∃ s, ¬supports s (.flip atom)) ∧ ¬accepts (.flip atom) ∧
    ¬evidence [] (.flip atom) ∧ ¬accepts target := by
  refine ⟨?_,?_,⟨true,fun h => h⟩,fun h => h true,
    fun h => h false (by simp) trivial,fun h => h false⟩
  · intro s
    cases s <;> trivial
  · intro s
    cases s
    · exact .inl trivial
    · exact .inr trivial

theorem local_pass :
    evidence [clue] (.flip atom) ∧
    WithR repeatName evidence [clue,mat atom target] target ∧
    (∀ p ∈ [clue,mat atom target], supports true p) ∧
    ¬WithR repeatName evidence [atom,mat atom target] target := by
  have g : evidence [clue] (.flip atom) := by
    intro s hy
    cases s
    · exact (show False from hy clue (by simp)).elim
    · exact fun h => h
  refine ⟨g,?_,?_,?_⟩
  · apply detach (p := atom)
    · intro s hy
      exact g s (fun p h => hy p (List.mem_cons.mpr (.inl (List.mem_singleton.mp h))))
    · exact .base (.hyp (by simp))
  · intro p h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · trivial
    · exact .inr trivial
  · intro h
    have s : safe (visible false) (val false) evidence := fun _ _ t => t false
    apply (show ¬supports false target from fun f => f)
    apply sound (states false) s h
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact weak_loss.1 _
    · exact weak_loss.2.1 _

theorem frontier {W : Type} (live p : W → Prop) :
    (∀ q : W → Prop, (∀ w, live w → p w ∨ q w) → ∀ w, live w → q w) ↔
    ∀ w, live w → ¬p w := by
  constructor
  · exact fun h => h (fun w => ¬p w) (fun w _ => Classical.em _)
  · exact fun h _ e w u => (e w u).resolve_left (h w u)

def heads : F → Prop
| .fact b => b = true
| .both a b => heads a ∧ heads b
| _ => True

theorem invariant {Γ : List F} {a : F} (h : Deriv repeatName false Γ a)
    (s : ∀ p ∈ Γ, heads p) : heads a := by
  induction h with
  | hyp m => exact s _ m
  | pair _ _ ih jh => exact ⟨ih s,jh s⟩
  | left _ ih => exact (ih s).1
  | right _ ih => exact (ih s).2
  | detach h => cases h
  | _ => trivial

theorem gain :
    (∀ p ∈ [clue,mat clue target], supports true p) ∧
    ¬Deriv repeatName false [clue,mat clue target] target ∧
    WithR repeatName (check repeatName) [clue,mat clue target] target := by
  refine ⟨?_,?_,ordinary _⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · trivial
    · exact .inr trivial
  · intro h
    apply Bool.noConfusion (invariant h ?_)
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact rfl
    · trivial

end Exchange

end Philosophy.Arguments.Liar
end
