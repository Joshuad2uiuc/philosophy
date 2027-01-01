module

public import Philosophy.Arguments.Noncontradiction.Reconstruction

/-!
# Aristotle — Noncontradiction

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Noncontradiction

/-!
## Alternative premises

Can a person make incompatible choices across cases while one judgment admits both answers?
-/

namespace Alternatives
open Reconstruction
variable {X A : Type}

def obey (cue : X → A) (m : X → Value) (act : A → Bool) :=
  ∀ x, ((m x).yes = true → act (cue x) = true) ∧
       ((m x).no = true → act (cue x) = false)

theorem cue_test (cue : X → A) (m : X → Value) :
    (∃ act, obey cue m act) ↔
      ∀ x y, cue x = cue y → (m x).yes = true → (m y).no ≠ true := by
  constructor
  · rintro ⟨act,h⟩ x y eq yes no
    have u := (h x).1 yes
    rw [eq] at u
    exact Bool.noConfusion (u.symm.trans ((h y).2 no))
  · intro sep
    classical
    refine ⟨fun c => decide (∃ x, cue x = c ∧ (m x).yes = true),?_⟩
    intro y
    exact ⟨fun yes => decide_eq_true ⟨y,rfl,yes⟩, fun no =>
      decide_eq_false fun ⟨x,eq,yes⟩ => sep x y eq yes no⟩

theorem full_resolution (m : X → Value) : (∃ act, obey id m act) ↔ Consistent m := by
  rw [cue_test]
  exact ⟨fun h x g => h x x rfl g.1 g.2,
    fun h x y e yes no => h y ⟨(show x = y from e) ▸ yes,no⟩⟩

theorem bridge (r : X → X → Prop) (m d : X → Value) (refl : ∀ x, r x x)
    (means : Signifies m d) (stable : Stable r d) :
    (∃ act, obey id m act) ↔ Countercase r d :=
  (full_resolution m).trans (boundary r m d refl means stable)

open Reconstruction.Definition Reconstruction.Definition.Case

def safe (x : Case) : Bool := decide (x = clear)

theorem choice :
    Glut (human disputed) ∧ ¬ (∃ act, obey id human act) ∧
    obey id (binary safe) safe ∧ safe clear = true ∧ safe disputed = false := by
  refine ⟨⟨rfl,rfl⟩,fun h => (full_resolution _).mp h disputed ⟨rfl,rfl⟩,?_,rfl,rfl⟩
  intro x
  cases x <;> simp [binary,safe]

theorem coarse :
    Consistent (binary safe) ∧ ¬ (∃ act, obey (fun _ => ()) (binary safe) act) := by
  refine ⟨(full_resolution _).mp ⟨safe,choice.2.2.1⟩,?_⟩
  intro h
  exact (cue_test _ _).mp h clear disputed rfl rfl rfl

theorem cautious :
    ∀ x, safe x = true ↔ ((human x).yes = true ∧ (human x).no = false) := by
  intro x
  cases x <;> simp [safe,human,positive,negative,both]
end Alternatives

/-!
## Boundary case

Can ‘human’ exclude a rival description while still supporting its own denial in one case?
-/

namespace Boundary
open Reconstruction

open Definition Definition.Case
variable {X : Type} (d : X → Value) (feature : X → Prop)

def excludes : Prop := ∀ x, (d x).yes = true → ¬ feature x
def covers (r : X → X → Prop) : Prop :=
  ∀ x, (d x).no = true → ∃ y, r x y ∧ feature y

theorem exclusion_test (r : X → X → Prop) (m : X → Value)
    (refl : ∀ x, r x x) (same : Signifies m d) (fixed : Stable r d)
    (apart : excludes d feature) (rich : ∀ x, (d x).yes = false → feature x) :
    Consistent m ↔ covers d feature r := by
  rw [boundary _ _ _ refl same fixed]
  constructor
  · intro h x n
    obtain ⟨y,a,b⟩ := h x n
    exact ⟨y,a,rich y b⟩
  · intro h x n
    obtain ⟨y,a,b⟩ := h x n
    refine ⟨y,a,?_⟩
    cases e : (d y).yes
    · rfl
    · exact (apart y e b).elim

def marked (x : Case) := x = beast

theorem contrast :
    (∃ x, marked x) ∧ (∃ x, (defining x).yes = true) ∧
    excludes defining marked ∧
    (∀ x, (defining x).yes = false → marked x) ∧
    Glut (human disputed) ∧ ¬ covers defining marked related := by
  have apart : excludes defining marked := by rintro _ h rfl; cases h
  have rich : ∀ x, (defining x).yes = false → marked x := by
    intro x h; cases x <;> first | rfl | cases h
  have glut : Glut (human disputed) := ⟨rfl,rfl⟩
  have eq := exclusion_test _ _ related human overlap.2.2.1 overlap.1
    overlap.2.2.2.2.1 apart rich
  exact ⟨⟨beast,rfl⟩,⟨clear,rfl⟩,apart,rich,glut,fun c => eq.mpr c disputed glut⟩

theorem widening :
    covers defining marked (fun _ _ => True) ∧
    Countercase (fun _ _ => True) defining ∧
    ¬ Stable (fun _ _ => True) defining ∧ ¬ Consistent human :=
  ⟨fun _ _ => ⟨beast,trivial,rfl⟩,fun _ _ => ⟨beast,trivial,rfl⟩,
    fun h => (by cases h clear rfl beast trivial),
    fun h => h disputed contrast.2.2.2.2.1⟩

theorem strict :
    excludes strictBiped marked ∧ covers strictBiped marked related ∧
    Consistent (fun x => conj (animal x) (strictBiped x)) := by
  refine ⟨?_,?_,strict_reading.2.2.1⟩
  · rintro _ h rfl; cases h
  · intro x n
    refine ⟨x,Iff.rfl,?_⟩
    cases x <;> first | rfl | cases n

theorem missing_feature :
    let d' : Nat → Value := fun i => if i = 0 then positive else negative
    Consistent d' ∧ Stable Eq d' ∧ excludes d' (fun i => i = 1) ∧
    ¬ covers d' (fun i => i = 1) Eq := by
  intro d'
  refine ⟨?_,?_,?_,?_⟩
  · intro x; unfold d'; split <;> simp [Glut,positive,negative]
  · rintro _ h _ rfl; exact h
  · rintro _ h rfl; cases h
  · intro h
    obtain ⟨_,rfl,hx⟩ := h 2 rfl
    cases hx
end Boundary

/-!
## Related arguments

Can opposition between quantified statements exclude simultaneous affirmation and denial of one
individual?
-/

namespace Exchange

open Reconstruction
variable {X : Type}
abbrev Subjects (X : Type) := (X → Prop) → Prop

def allYes (m : X → Value) (s : X → Prop) := ∀ x, s x → (m x).yes = true
def allNo (m : X → Value) (s : X → Prop) := ∀ x, s x → (m x).no = true
def someYes (m : X → Value) (s : X → Prop) := ∃ x, s x ∧ (m x).yes = true
def someNo (m : X → Value) (s : X → Prop) := ∃ x, s x ∧ (m x).no = true
def separate (m : X → Value) (s : X → Prop) :=
  ¬(allYes m s ∧ someNo m s) ∧ ¬(allNo m s ∧ someYes m s)
def square (F : Subjects X) (m : X → Value) := ∀ s, F s → separate m s
def external (m : X → Value) (s : X → Prop) :=
  ¬(allYes m s ∧ ¬allYes m s) ∧ ¬(allNo m s ∧ ¬allNo m s)
def cover (F : Subjects X) (r : X → X → Prop) :=
  ∀ x, ∃ s, F s ∧ s x ∧ ∀ y, s y → r x y

theorem downstream {m : X → Value} (ok : Consistent m) (F : Subjects X) : square F m := by
  intro s _
  constructor
  · rintro ⟨h,x,t,u⟩
    exact ok x ⟨h x t,u⟩
  · rintro ⟨h,x,t,u⟩
    exact ok x ⟨u,h x t⟩

theorem change_denial (m : X → Value) (s : X → Prop) : external m s :=
  ⟨fun h => h.2 h.1,fun h => h.2 h.1⟩

theorem individuals (m : X → Value) (x : X) :
    separate m (fun y => y = x) ↔ ¬Glut (m x) := by
  constructor
  · exact fun h g => h.1 ⟨fun y e => e.symm ▸ g.1,x,rfl,g.2⟩
  · intro no
    constructor
    · rintro ⟨a,_,rfl,k⟩
      exact no ⟨a _ rfl,k⟩
    · rintro ⟨a,_,rfl,k⟩
      exact no ⟨k,a _ rfl⟩

theorem empty_class (m : X → Value) :
    separate m (fun _ => False) ∧ allYes m (fun _ => False) ∧ allNo m (fun _ => False) :=
  ⟨⟨fun ⟨_,_,f,_⟩ => f,fun ⟨_,_,f,_⟩ => f⟩,
    fun _ f => f.elim,fun _ f => f.elim⟩

theorem recover {F : Subjects X} {r : X → X → Prop} {d : X → Value}
    (c : cover F r) (fix : Stable r d) (test : square F d) : Consistent d := by
  rintro x ⟨a,b⟩
  obtain ⟨s,f,t,u⟩ := c x
  exact (test s f).1 ⟨fun y h => fix x a y (u y h),x,t,b⟩

theorem return_to_definition {F : Subjects X} {r : X → X → Prop} {m d : X → Value}
    (refl : ∀ x, r x x) (defn : Signifies m d) (fix : Stable r d) (c : cover F r) :
    square F d ↔ Countercase r d := by
  have same : m = d := funext defn
  subst m
  exact ⟨fun s => (boundary _ _ _ refl defn fix).mp (recover c fix s),
    fun h => downstream (elenchus _ _ _ defn fix h) F⟩

theorem precise (F : Subjects X) (r : X → X → Prop)
    (refl : ∀ x, r x x) (tran : ∀ x y z, r x y → r y z → r x z) :
    (∀ d, Stable r d → square F d → Consistent d) ↔ cover F r := by
  classical
  refine ⟨?_,fun c _ h => recover c h⟩
  intro law x
  let m : X → Value := fun y => ⟨decide (r x y), decide (y = x)⟩
  have yes (y) : (m y).yes = true ↔ r x y := by simp [m]
  have no (y) : (m y).no = true ↔ y = x := by simp [m]
  have st : Stable r m :=
    fun y a z b => (yes z).mpr (tran x y z ((yes y).mp a) b)
  apply Classical.byContradiction
  intro missing
  apply law m st _ x ⟨(yes x).mpr (refl x),(no x).mpr rfl⟩
  intro s h
  constructor
  · rintro ⟨a,y,t,k⟩
    have eq := (no y).mp k
    exact missing ⟨s,h,eq ▸ t,fun z p => (yes z).mp (a z p)⟩
  · rintro ⟨a,y,t,_⟩
    have eq := (no y).mp (a y t)
    refine missing ⟨s,h,eq ▸ t,?_⟩
    intro z p
    rw [(no z).mp (a z p)]
    exact refl _

theorem two_members (d : Bool → Value) (answer : ∀ x, Answered (d x))
    (test : separate d (fun _ => True)) : Consistent d := by
  rintro x ⟨p,n⟩
  rcases answer (!x) with a|a
  · apply test.1
    refine ⟨?_,x,trivial,n⟩
    intro y _
    cases x <;> cases y <;> assumption
  · apply test.2
    refine ⟨?_,x,trivial,p⟩
    intro y _
    cases x <;> cases y <;> assumption

def mixed (x : X) (s : X → Prop) (p : X → Prop) :=
  (∃ y, s y ∧ ¬p y) ∧ ∃ z, s z ∧ z ≠ x ∧ p z

-- p marks the cases assigned positive support, with x additionally negative.
theorem answered_test (F : Subjects X) (r : X → X → Prop) :
    (∀ d, Stable r d → (∀ y, Answered (d y)) → square F d → Consistent d) ↔
    ¬∃ x p, p x ∧ (∀ y z, p y → r y z → p z) ∧
      (∀ s, F s → s x → mixed x s p) := by
  classical
  constructor
  · rintro h ⟨x,p,a,t,u⟩
    let m : X → Value := fun y => ⟨decide (p y),decide (y = x ∨ ¬p y)⟩
    have yes (y) : (m y).yes = true ↔ p y := by simp [m]
    have no (y) : (m y).no = true ↔ y = x ∨ ¬p y := by simp [m]
    have st : Stable r m := fun y b z k => (yes z).mpr (t y z ((yes y).mp b) k)
    have ans : ∀ y, Answered (m y) := by
      intro y
      by_cases b : p y
      · exact .inl ((yes y).mpr b)
      · exact .inr ((no y).mpr (.inr b))
    apply h m st ans _ x ⟨(yes x).mpr a,(no x).mpr (.inl rfl)⟩
    intro s hs
    constructor
    · rintro ⟨b,y,k,n⟩
      have e := ((no y).mp n).resolve_right (fun f => f ((yes y).mp (b y k)))
      obtain ⟨z,hz,g⟩ := (u s hs (e ▸ k)).1
      exact g ((yes z).mp (b z hz))
    · rintro ⟨b,y,k,n⟩
      have e := ((no y).mp (b y k)).resolve_right (fun f => f ((yes y).mp n))
      obtain ⟨z,hz,g,j⟩ := (u s hs (e ▸ k)).2
      exact ((no z).mp (b z hz)).elim g (fun f => f j)
  · rintro h d st ans ok x ⟨a,b⟩
    refine h ⟨x,fun y => (d y).yes = true,a,fun y z t s => st y t z s,?_⟩
    intro s hs k
    constructor
    · apply Classical.byContradiction
      intro miss
      exact (ok s hs).1 ⟨fun y t => Classical.byContradiction
        (fun n => miss ⟨y,t,n⟩),x,k,b⟩
    · apply Classical.byContradiction
      intro miss
      apply (ok s hs).2
      refine ⟨?_,x,k,a⟩
      intro z zz
      by_cases eq : z = x
      · exact eq.symm ▸ b
      · exact (ans z).resolve_left (fun y => miss ⟨z,zz,eq,y⟩)

open Reconstruction.Definition Reconstruction.Definition.Case

theorem coarse :
    Signifies human defining ∧ Stable related defining ∧
    (∀ x, Answered (human x)) ∧ separate human (fun _ => True) ∧
    ¬separate human (related disputed) ∧ external human (related disputed) ∧
    Glut (human disputed) ∧ ¬Countercase related defining := by
  obtain ⟨a,_,_,_,b,c,d,e,_⟩ := overlap
  refine ⟨a,b,c,⟨fun h => Bool.noConfusion (h.1 beast trivial),
      fun h => Bool.noConfusion (h.1 clear trivial)⟩,?_,change_denial _ _,d,e⟩
  intro t
  apply t.1
  refine ⟨?_,disputed,Iff.rfl,rfl⟩
  intro y hy
  rw [a y]
  exact b disputed rfl y hy

theorem strict : Consistent strictBiped ∧
    (∀ F, square F strictBiped) := by
  have c : Consistent strictBiped := by
    intro x
    cases x <;> unfold Glut <;> decide
  exact ⟨c,downstream c⟩

end Exchange

end Philosophy.Arguments.Noncontradiction
end
