module

public import Philosophy.Arguments.Becoming.Reconstruction

/-!
# Hegel — Being, nothing and becoming

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Becoming

/-!
## Alternative premises

Can the direction of becoming be recovered without changing the descriptions of the endpoints?
-/

namespace Alternatives
open Reconstruction Reconstruction.Role

variable {A : Type}
def alternating (v : Role → A) : Nat → Role → List A
  | 0, x => [v x]
  | n+1, x => v x :: alternating v n (other x)

theorem no_origin (v : Role → A) (eq : v being = v nothing) (n : Nat) :
    alternating v n being = alternating v n nothing := by
  induction n with
  | zero => simp [alternating,eq]
  | succ n ih =>
    simp only [alternating,other]; rw [←eq,ih]

def reads (tag : Role → Role → A) :=
  ∃ decode : A → Role, ∀ x y, pass x y → decode (tag x y) = x

theorem boundary (tag : Role → Role → A) :
    reads tag ↔ tag being nothing ≠ tag nothing being := by
  constructor
  · rintro ⟨d,h⟩ eq
    have hn := h nothing being rfl
    rw [←eq,h being nothing rfl] at hn
    contradiction
  · intro ne
    classical
    refine ⟨fun a => if a = tag being nothing then being else nothing, ?_⟩
    rintro x _ rfl
    cases x <;> simp [other,ne.symm]

def mark (x _ : Role) := decide (x = being)

theorem separate :
    ForcesBoth blank being nothing ∧ ¬OnContents blank pass ∧
    reads mark ∧ ¬reads (fun _ _ => false) ∧
    (∀ t : Role → Role → A, (∀ x y, t x y = t (other x) (other y)) → ¬reads t) :=
  ⟨static_overlap.1,static_overlap.2.2.2.2,(boundary _).mpr (by decide),
    fun h => (boundary _).mp h rfl,fun _ same h => (boundary _).mp h (same being nothing)⟩

def phase (x y : Role) : Option Role := if x = y then none else some x

def complete (tag : Role → Role → A) :=
  ∃ decode : A → Option Role, ∀ x y, decode (tag x y) = phase x y

theorem rest :
    complete phase ∧ ¬∃ tag : Role → Role → Bool, complete tag := by
  refine ⟨⟨id,fun _ _ => rfl⟩, ?_⟩
  rintro ⟨t,d,h⟩
  have a := h being nothing
  have b := h nothing being
  have c := h being being
  cases ha : t being nothing <;> cases hb : t nothing being <;>
    cases hc : t being being <;> simp [ha,hb,hc,phase] at a b c <;> grind

end Alternatives

/-!
## Boundary case

Does the availability of a stable result in both directions of becoming force reciprocal
passage to end?
-/

namespace Boundary
open Reconstruction Reconstruction.Role
inductive Stage where
  | moving (r : Role)
  | unity
open Stage
abbrev Route := Nat → Stage
abbrev Exits := Role → Prop

def edge (e : Exits) : Stage → Stage → Prop
  | moving a, moving b => pass a b
  | moving a, unity => e a
  | unity, y => y = unity
def valid (e : Exits) (s : Route) := ∀ i, edge e (s i) (s (i+1))
def settled (s : Route) := ∃ i, s i = unity
def enabled (e : Exits) : Stage → Prop
  | moving a => e a
  | unity => False
def taken (e : Exits) (s : Route) (i : Nat) :=
  enabled e (s i) ∧ s (i+1) = unity
def weak (e : Exits) (s : Route) :=
  ∀ n, (∀ j, n ≤ j → enabled e (s j)) → ∃ k, n ≤ k ∧ taken e s k
def strong (e : Exits) (s : Route) :=
  ∀ n, (∀ j, n ≤ j → ∃ i, j ≤ i ∧ enabled e (s i)) → ∃ k, n ≤ k ∧ taken e s k
def turn : Nat → Role
  | 0 => being
  | n+1 => other (turn n)
def spin (i : Nat) := moving (turn i)
def ends (a : Role) : Route
  | 0 => moving a
  | _+1 => unity

theorem original (e : Exits) :
    let r := fun x y => edge e (moving x) (moving y)
    Movement r ∧ ForcesBoth blank being nothing ∧ ¬ OnContents blank r := by
  have h := distinct_roles.2.2.1
  have f := (forces_both_iff blank being nothing).mpr rfl
  exact ⟨h,f,(movement_vs_substitution blank pass h).mp f⟩

theorem control (e : Exits) :
    valid e spin ∧ ¬ settled spin := by
  exact ⟨fun _ => rfl, fun ⟨_,h⟩ => nomatch h⟩

theorem witness (e : Exits) (a : Role) (h : e a) :
    valid e (ends a) ∧ settled (ends a) ∧ strong e (ends a) ∧ weak e (ends a) := by
  refine ⟨?_,⟨1,rfl⟩,?_,?_⟩
  · intro i
    cases i
    · exact h
    · exact rfl
  · intro n ready
    obtain ⟨i,hi,on⟩ := ready (n+1) (by omega)
    cases i
    · omega
    · exact False.elim on
  · intro n ready
    exact False.elim (ready (n+1) (by omega))

theorem both_appear (e : Exits) (s : Route) (h : valid e s) (openRun : ¬ settled s)
    (r : Role) (n : Nat) : ∃ j, n ≤ j ∧ s j = moving r := by
  have step := h n
  cases left : s n with
  | unity => exact False.elim (openRun ⟨n,left⟩)
  | moving a =>
    cases right : s (n+1) with
    | unity => exact False.elim (openRun ⟨_,right⟩)
    | moving b =>
      rw [left,right] at step
      change b = other a at step
      subst b
      by_cases eq : a = r
      · exact ⟨n,Nat.le_refl _,eq ▸ left⟩
      · have er : other a = r := by cases a <;> cases r <;> simp_all [other]
        exact ⟨n+1,by omega,er ▸ right⟩

theorem avoids (e : Exits) (r : Role) (no : ¬ e r) : weak e spin := by
  intro n always
  obtain ⟨j,le,eq⟩ := both_appear e spin (control e).1 (control e).2 r n
  have h := always j le
  rw [eq] at h
  exact False.elim (no h)

theorem continuous (e : Exits) :
    (∀ s, valid e s → weak e s → settled s) ↔ ∀ r, e r := by
  constructor
  · intro must r
    apply Classical.byContradiction
    intro no
    exact (control e).2 (must spin (control e).1 (avoids _ _ no))
  · intro all s _ fair
    apply Classical.byContradiction
    intro never
    have active : ∀ j, 0 ≤ j → enabled e (s j) := by
      intro j _
      cases eq : s j with
      | unity => exact False.elim (never ⟨j,eq⟩)
      | moving r => exact all r
    obtain ⟨j,_,_,endAt⟩ := fair 0 active
    exact never ⟨_,endAt⟩

theorem frequent (e label : Exits) (r : Role) (hr : label r)
    (s : Route) (h : valid e s) (fair : strong label s) : settled s := by
  apply Classical.byContradiction
  intro never
  have often : ∀ j, 0 ≤ j → ∃ i, j ≤ i ∧ enabled label (s i) := by
    intro j _
    obtain ⟨i,hi,eq⟩ := both_appear e s h never r j
    refine ⟨i,hi,?_⟩
    rw [eq]
    exact hr
  obtain ⟨_,_,_,endAt⟩ := fair 0 often
  exact never ⟨_,endAt⟩

theorem recurrent (e : Exits) :
    (∀ s, valid e s → strong e s → settled s) ↔ ∃ r, e r := by
  constructor
  · intro must
    apply Classical.byContradiction
    intro no
    apply (control e).2
    apply must spin (control e).1
    intro n often
    obtain ⟨i,_,on⟩ := often n (Nat.le_refl _)
    exact False.elim (no ⟨turn i,on⟩)
  · rintro ⟨r,hr⟩
    exact frequent e e r hr

def bothExits : Exits := fun _ => True
def tagged (r : Role) : Exits := fun t => t = r

theorem relabel :
    valid bothExits spin ∧ ¬ settled spin ∧ (∀ r, weak (tagged r) spin) ∧
    (∀ s, valid bothExits s → weak bothExits s → settled s) ∧
    (∀ s, valid bothExits s → (∀ r, strong (tagged r) s) → settled s) := by
  exact ⟨(control _).1, (control bothExits).2,
    fun r => avoids (tagged r) (other r) (reversed r).2,
    (continuous _).mpr (fun _ => True.intro),
    fun s h fair => frequent _ (tagged being) being rfl s h (fair being)⟩

theorem live :
    valid bothExits (ends being) ∧ settled (ends being) ∧
    ∀ r, strong (tagged r) (ends being) := by
  have w := witness bothExits being True.intro
  refine ⟨w.1,w.2.1,?_⟩
  intro r n h
  obtain ⟨i,hi,on⟩ := h (n+1) (by omega)
  cases i
  · omega
  · exact False.elim on

theorem enduring (e : Exits) (s : Route) (h : valid e s) (n : Nat) (hn : s n = unity) :
    ∀ i, s (n+i) = unity := by
  intro i
  induction i with
  | zero => exact hn
  | succ i ih =>
    have step := h (n+i)
    rw [ih] at step
    exact step

end Boundary

/-!
## Related arguments

Does Kant’s hundred-thaler contrast show how to distinguish the two directions of becoming
while preserving the emptiness of the terms?
-/

namespace Exchange

open Reconstruction Reconstruction.Role

variable {A C D : Type}

def implements (v : A → D) (f : A → C → Prop) :=
  ∃ g : D → C → Prop, ∀ x c, f x c ↔ g (v x) c

theorem substitution (v : A → D) (f : A → C → Prop) :
    implements v f ↔ ∀ c, Congruent v (fun x => f x c) := by
  constructor
  · rintro ⟨g,h⟩ c x y eq
    change f x c ↔ f y c
    rw [h x c,h y c,eq]
  · intro ok
    refine ⟨fun d c => ∃ x, v x = d ∧ f x c,?_⟩
    intro x c
    exact ⟨fun h => ⟨x,rfl,h⟩,fun ⟨y,e,h⟩ => (ok c y x e).mp h⟩

theorem identity (f : A → C → D) (a b : A) (h : a = b) (c : C) :
    f a c = f b c := congrArg (fun x => f x c) h

def amount (_ : Role) := 100
def holding (x : Role) (base : Nat) :=
  match x with
  | being => base + amount x
  | nothing => base
def affords (x : Role) (b : Nat) (cost : Nat) := cost ≤ holding x b

theorem kant (b : Nat) :
    amount being = amount nothing ∧ holding nothing b < holding being b ∧
    ¬implements amount (fun x c => affords x b c) := by
  refine ⟨rfl,by simp [holding,amount],?_⟩
  intro h
  have e := (substitution _ _).mp h (b+100) being nothing rfl
  simp [affords,holding,amount] at e
  omega

theorem cost_test (b c : Nat) :
    ¬Congruent amount (fun x => affords x b c) ↔ b < c ∧ c ≤ b+100 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro x y _
    cases x <;> cases y <;> simp [affords,holding,amount] <;> omega
  · intro d h
    have e := h being nothing rfl
    simp [affords,holding,amount] at e
    omega

theorem indifferent : (∀ x, affords x 200 100) ∧
    Congruent amount (fun x => affords x 200 100) ∧
    holding nothing 200 ≠ holding being 200 := by
  have all : ∀ x, affords x 200 100 := by
    intro x
    cases x <;> simp [affords,holding,amount]
  exact ⟨all,fun x y _ => iff_of_true (all x) (all y),by decide⟩

abbrev Response := Role → Role → Prop
def symmetric (f : Response) := ∀ x y, f x y ↔ f (other x) (other y)
def detect (f : Response) (c : Role) := fun x => f x c

theorem profiles (f : Response) (h : symmetric f) (x y : Role) :
    f x y ↔ if x = y then f being being else f being nothing := by
  cases x <;> cases y
  · exact Iff.rfl
  · exact Iff.rfl
  · exact h _ _
  · exact h _ _

theorem constant (f : Response) (h : symmetric f) :
    implements blank f ↔ ∀ x y, f x y ↔ f being being := by
  constructor
  · intro v x y
    have diff := (substitution _ _).mp v being nothing being rfl
    cases x <;> cases y
    · exact Iff.rfl
    · exact (h _ _).trans diff
    · exact diff
    · exact h _ _
  · intro a
    exact ⟨fun _ _ => f being being,a⟩

def matched (x c : Role) := x = c

theorem example_pair :
    symmetric matched ∧ ¬implements blank matched ∧
    (∀ c, ReadsDirection (detect matched c) being nothing) := by
  have inv : symmetric matched := by
    intro x y
    cases x <;> cases y <;> simp [matched,other]
  refine ⟨inv,?_,?_⟩
  · intro h
    exact (show being ≠ nothing by decide) (((constant _ inv).mp h _ _).mpr rfl)
  · intro c
    apply (direction_iff _ _ _).mpr
    intro h
    cases c
    · exact (show nothing ≠ being by decide) (Eq.mp h rfl)
    · exact (show being ≠ nothing by decide) (Eq.mpr h rfl)

theorem changes_context :
    implements blank (fun _ c => c = being) ∧
    ¬implements blank (fun x _ => x = being : Role → Role → Prop) ∧
    (detect matched being being ↔ detect matched nothing nothing) := by
  refine ⟨⟨fun _ c => c = being,fun _ _ => Iff.rfl⟩,?_,iff_of_true rfl rfl⟩
  intro h
  exact distinct_roles.2.2.2.2 ((substitution _ _).mp h being)

def internal (choose : Role → Role → Role) :=
  ∀ x y, choose (other x) (other y) = other (choose x y)
def observation (f : Response) (choose : Role → Role → Role) (x y : Role) :=
  (f x (choose x y),f y (choose x y))

theorem exchange (f : Response) (choose : Role → Role → Role)
    (sym : symmetric f) (localChoice : internal choose) :
    observation f choose being nothing = observation f choose nothing being := by
  have h := localChoice being nothing
  change choose nothing being = other (choose being nothing) at h
  unfold observation
  rw [h]
  exact Prod.ext (propext (sym _ _)) (propext (sym _ _))

theorem positions : internal (fun x _ => x) ∧ internal (fun _ y => y) ∧
    ¬internal (fun _ _ => being) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun h => (show being ≠ nothing by decide) (h being nothing)⟩

theorem anchored (choose : Role → Role → Role) :
    observation matched choose being nothing ≠ observation matched choose nothing being ↔
      choose being nothing = choose nothing being := by
  unfold observation matched
  cases choose being nothing <;> cases choose nothing being <;> simp

theorem return_case :
    ForcesBoth blank being nothing ∧ ¬OnContents blank pass ∧
    (∀ c, ¬ForcesBoth (detect matched c) being nothing ∧
      OnContents (detect matched c) pass) ∧
    ¬Movement still := by
  have motion := distinct_roles.2.2.1
  have f := static_overlap.1
  refine ⟨f,(movement_vs_substitution _ _ motion).mp f,?_,static_overlap.2.2.1⟩
  intro c
  have d := (direction_iff _ _ _).mp (example_pair.2.2 c)
  exact ⟨fun h => d ((forces_both_iff _ _ _).mp h),
    (movement_on_contents_iff _ _ motion).mpr d⟩

end Exchange

end Philosophy.Arguments.Becoming
end
