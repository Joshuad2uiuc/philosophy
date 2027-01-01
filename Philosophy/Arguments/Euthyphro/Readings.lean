module

public import Philosophy.Arguments.Euthyphro.Reconstruction

/-!
# Plato — The Euthyphro dilemma

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Euthyphro

/-!
## Alternative premises

Can a god’s motive depend on other approvals without making unanimous love explain itself?
-/

namespace Alternatives
open Reconstruction

-- Two gods. The observed profile is fixed by the original panel.
abbrev Profile := Bool → Prop
abbrev Basis := Bool → Bool → Profile → Prop
def actual (x : Bool) : Profile := fun g => panel g x
def withdraw (x g : Bool) : Profile := fun h => h ≠ g ∧ actual x h
def noneVote : Profile := fun _ => False
def unanimous : Basis := fun _ _ v => ∀ h, v h
def independent : Basis := fun x _ _ => x = true
def peer : Basis := fun _ g v => v (!g)

def fits (b : Basis) := ∀ x g, b x g (actual x) ↔ separate.holds x separate.piety
def own (b : Basis) := ∀ g, b true g (withdraw true g)
def joint (b : Basis) := ∀ g, b true g noneVote

theorem agreement : fits unanimous ∧ fits independent ∧
    merged.Motive reason ∧ merged.Status application :=
  ⟨fun x _ => (panel_vote x).symm, fun _ _ => Iff.rfl,
    split_senses.2.2.2.2.1.2.2, split_senses.2.2.2.2.2.1.2.2⟩

theorem self_test : ¬ own unanimous ∧ own independent ∧ joint independent :=
  ⟨fun h => (h true true).1 rfl, fun _ => rfl, fun _ => rfl⟩

-- The peer motive holds for both at the approved act, but one could
-- also object that it can hold outside the pious case. Guard it by x.
def guarded : Basis := fun x g v => x = true ∧ peer x g v

theorem two_cycle : fits guarded ∧ own guarded ∧ ¬ joint guarded := by
  refine ⟨fun x g => ⟨fun h => h.1, fun hx => ⟨hx, Or.inl hx⟩⟩, ?_,
    fun h => (h true).2⟩
  intro g
  exact ⟨rfl, by cases g <;> decide, Or.inl rfl⟩

def stable (b : Basis) := ∀ g v, b true g v

theorem separate_basis (b : Basis) (mono : ∀ g v w, (∀ i, v i → w i) →
    b true g v → b true g w) : stable b ↔ joint b :=
  ⟨fun h g => h g noneVote, fun h g v => mono g noneVote v
    (fun _ hv => False.elim hv) (h g)⟩

def anchored : Basis := fun x g v => x = true ∧ (g = true ∨ v true)
def stage (b : Basis) : Nat → Profile
  | 0 => noneVote
  | n+1 => fun g => b true g (stage b n)

def founded (b : Basis) := ∃ n, ∀ g, stage b n g

theorem without_seed (b : Basis) (blocked : ∀ g v, b true g v → ∃ i, v i) :
    ¬ founded b := by
  have empty : ∀ n g, ¬ stage b n g := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro g hg
      obtain ⟨i, hi⟩ := blocked g (stage b n) hg
      exact ih i hi
  rintro ⟨n, h⟩
  exact empty n true (h true)

theorem retest :
    fits anchored ∧ own anchored ∧ ¬ joint anchored ∧ founded anchored ∧
    founded independent ∧ ¬ founded guarded ∧ ¬ founded unanimous := by
  refine ⟨fun _ _ => ⟨fun h => h.1, fun hx => ⟨hx, Or.inr (Or.inr rfl)⟩⟩,
    ?_, fun h => (h false).2.elim Bool.false_ne_true (fun ht => ht),
    ⟨2, fun _ => ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩, ⟨1, fun _ => rfl⟩,
    without_seed _ (fun g _ h => ⟨!g, h.2⟩), without_seed _ (fun _ _ h => ⟨true, h true⟩)⟩
  intro g
  cases g
  · exact ⟨rfl, Or.inr ⟨by decide, Or.inl rfl⟩⟩
  · exact ⟨rfl, Or.inl rfl⟩

end Alternatives

/-!
## Boundary case

Does refusing to cite the gods’ love as its own reason distinguish the property or only the
proposed definition?
-/

namespace Boundary
open Reconstruction
variable {A G D : Type} (s : Scene A G D)

def Replace (eqv : D → D → Prop) (e : Because A D) :=
  ∀ x a b, eqv a b → e x a s.love → e x b s.love

theorem local_test (eqv : D → D → Prop) (e : Because A D) (m : s.Motive e)
    (x : A) (active : s.holds x s.piety) (ban : ¬ e x s.approved s.love)
    (transfer : Replace s eqv e) : ¬ eqv s.piety s.approved :=
  fun pair => ban (transfer x _ _ pair (m x active))

theorem overreach (x : A) (active : s.holds x s.piety) (agree : s.Coextensive)
    (e : Because A D) (u : s.Unified e) :
    ¬ Replace s (fun a b => ∀ y, s.holds y a ↔ s.holds y b) e :=
  fun t => local_test s _ e u.2.2.1 x active (s.two_directions u active).2.1.2 t agree

def variant (a : Nat) := if a = 3 then 0 else a
def denotes (a : Nat) := if variant a = 2 then 0 else variant a
def pull (x : Bool) (a b : Nat) := separate.minimal x (variant a) (variant b)

theorem admitted : separate.Unified pull := by
  have u : separate.Unified separate.minimal := by
    refine ⟨fun _ _ _ h => ⟨h.1,h.1⟩,?_,fun _ h => ⟨h,Or.inl ⟨rfl,rfl⟩⟩,
      fun _ h => ⟨h,Or.inr ⟨rfl,rfl⟩⟩⟩
    unfold Strict Scene.minimal separate
    grind
  exact ⟨fun _ _ _ h => ⟨h.1,h.1⟩,fun _ _ _ h => u.2.1 _ _ _ h,
    u.2.2.1,u.2.2.2⟩

theorem competing :
    separate.Correct ∧ separate.Coextensive ∧
    (∀ x a, separate.holds x a ↔ (fun _ : Nat => x = true) (denotes a)) ∧
    denotes separate.piety = denotes separate.approved ∧
    pull true 3 separate.love ∧ ¬ pull true separate.approved separate.love ∧
    Replace separate (fun a b => variant a = variant b) pull ∧
    ¬ Replace separate (fun a b => denotes a = denotes b) pull := by
  have ban := (separate.two_directions admitted (x:=true) rfl).2.1.2
  refine ⟨agreement_model.1,agreement_model.2.1,fun _ _ => Iff.rfl,rfl,
    admitted.2.2.1 true rfl,ban,?_,?_⟩
  · intro x a b same h
    unfold pull at *
    rw [← same]
    exact h
  · exact fun t => local_test separate _ pull admitted.2.2.1 true rfl ban t rfl

/- Hold one act and one responding god fixed. In every test,
unanimous approval requires at least this god's response. -/
variable {V K : Type} (ref : Nat → K) (has : V → K → Prop) (responds : V → Prop)

def apart := ∃ w, has w (ref separate.piety) ∧ ¬ responds w

theorem independence
    (status : ∀ w, has w (ref separate.approved) → responds w)
    (free : apart ref has responds) : ref separate.piety ≠ ref separate.approved := by
  obtain ⟨w,h,n⟩ := free
  intro eq
  rw [eq] at h
  exact n (status w h)

theorem necessary_response
    (always : ∀ w, has w (ref separate.piety) → responds w) :
    ¬ apart ref has responds :=
  fun ⟨w,h,n⟩ => n (always w h)

def test (w : Bool) (a : Nat) := a = 0 ∨ w = true

theorem withdrawal :
    (∀ a, test true (variant a) ↔ separate.holds true a) ∧
    (∀ w, test w (variant separate.approved) → w = true) ∧
    apart variant test (fun w => w = true) ∧
    ¬ apart variant (fun w _ => w = true) (fun w => w = true) ∧
    variant separate.piety ≠ variant separate.approved := by
  have status : ∀ w, test w (variant separate.approved) → w = true :=
    fun _ h => h.resolve_left (by decide)
  have free : apart variant test (fun w => w = true) :=
    ⟨false,Or.inl rfl,fun h => Bool.noConfusion h⟩
  exact ⟨fun _ => ⟨fun _ => rfl,fun _ => Or.inr rfl⟩,status,free,
    necessary_response _ _ _ (fun _ h => h),independence _ _ _ status free⟩

end Boundary

/-!
## Related arguments

When does service repeat a rejected definition of piety?
-/

namespace Exchange

open Reconstruction
variable {A G D : Type} (s : Scene A G D)
variable (service pleasing : A → Prop)

def Account :=
  (∀ x, s.holds x s.piety ↔ service x) ∧ (∀ x, service x → pleasing x)
def Dear := ∀ x, service x → ∀ g, s.loves g x
def Converse := ∀ x, (∀ g, s.loves g x) → service x

theorem closing (account : Account s service pleasing) (truth : s.Correct)
    (dear : Dear s service) (back : Converse s service) :
    s.Coextensive ∧ (∀ x, s.holds x s.approved → pleasing x) := by
  have same := fun x => (truth x).2.trans (truth x).1
  have both : s.Coextensive := fun x =>
    (account.1 x).trans ((Iff.intro (dear x) (back x)).trans (same x).symm)
  exact ⟨both,fun x b => account.2 x ((account.1 x).mp ((both x).mpr b))⟩

def panelCase (yes : Bool → Prop) : Scene Bool Bool Nat :=
  { separate with holds := fun x a => if a = 0 then yes x else x = true }

theorem controls :
    let all : Bool → Prop := fun _ => True
    let none : Bool → Prop := fun _ => False
    (panelCase all).Correct ∧ Account (panelCase all) all all ∧
    Converse (panelCase all) all ∧ ¬ Dear (panelCase all) all ∧
    ¬ (panelCase all).Coextensive ∧
    (panelCase none).Correct ∧ Account (panelCase none) none all ∧
    Dear (panelCase none) none ∧ ¬ Converse (panelCase none) none ∧
    ¬ (panelCase none).Coextensive := by
  have t (r : Bool → Prop) : (panelCase r).Correct :=
    fun x => ⟨panel_vote x,Iff.rfl⟩
  exact ⟨t _,⟨fun _ => Iff.rfl,fun _ _ => trivial⟩,fun _ _ => trivial,
    fun d => Bool.false_ne_true ((panel_vote _).mpr (d false trivial)),
    fun h => Bool.false_ne_true ((h false).mp trivial),
    t _,⟨fun _ => Iff.rfl,fun _ _ => trivial⟩,fun _ n => n.elim,
    fun c => c true ((panel_vote _).mp rfl),fun h => (h true).mpr rfl⟩

theorem return_criterion (account : Account s service pleasing) (truth : s.Correct)
    (dear : Dear s service) (back : Converse s service) (yes : ∃ x, service x) :
    (∃ e, s.Unified e) ↔
    s.piety ≠ s.love ∧ s.love ≠ s.approved ∧ s.piety ≠ s.approved := by
  obtain ⟨x,h⟩ := yes
  exact s.explanation_criterion truth (closing s _ _ account truth dear back).1
    ⟨x,(account.1 x).mpr h⟩

def tribute (x : Bool) := x = true
def generous : Scene Bool Bool Nat :=
  { separate with
    holds := fun x a => a ≠ 0 ∨ x = true
    loves := fun _ _ => True }

theorem extra_gift :
    generous.Correct ∧ Account generous tribute tribute ∧
    (∃ x, tribute x) ∧ Dear generous tribute ∧
    ¬Converse generous tribute ∧ ¬ generous.Coextensive := by
  simp [generous,separate,Scene.Correct, Account, Dear, Converse, Scene.Coextensive,
    tribute, Bool.forall_bool]

def Final (t : Scene Bool Bool Nat) :=
    t.Correct ∧ Account t tribute tribute ∧ Dear t tribute ∧ Converse t tribute

def joined : Scene Bool Bool Nat := {separate with approved := 0}

theorem direct :
    Final separate ∧ Final joined ∧
    (∃ e, separate.Unified e) ∧ ¬∃ e, joined.Unified e := by
  have good : Final separate :=
    ⟨agreement_model.1,⟨fun _ => Iff.rfl,fun _ h => h⟩,
      fun x => (panel_vote x).mp,fun x => (panel_vote x).mpr⟩
  have j : Final joined := ⟨good.1,good.2⟩
  exact ⟨good,j,agreement_model.2.2.2.2.2,fun e =>
    ((return_criterion joined _ _ j.2.1 j.1 j.2.2.1 j.2.2.2 ⟨true,rfl⟩).mp e).2.2 rfl⟩

def via (middle : D) (e : Because A D) :=
  s.Factive e ∧ Strict e ∧ s.Status e ∧
    ∀ x, s.holds x s.piety → e x s.piety middle ∧ e x middle s.love

def arc (last a b : Nat) :=
  (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = last)

def chain (last : Nat) (x : Bool) (a b : Nat) := tribute x ∧ arc last a b

theorem reroute :
    via joined 3 (chain 0) ∧ ¬joined.Motive (chain 0) ∧
    via separate 3 (chain 2) ∧ ¬separate.Motive (chain 2) := by
  unfold via Scene.Factive Strict Scene.Status Scene.Motive joined separate
  simp [chain,tribute,arc]
  grind

def popular (t : Scene Bool Bool Nat) (v : Bool → Prop) :=
  ∀ x, v x ↔ ∃ g, t.loves g x

theorem some_god :
    let all : Bool → Prop := fun _ => True
    let t := panelCase all
    t.Correct ∧ popular t all ∧ Account t all all ∧
    ¬t.Coextensive ∧ ¬∃ e, t.Unified e := by
  refine ⟨controls.1,fun x => ⟨fun _ => ⟨true,Or.inr rfl⟩,fun _ => trivial⟩,
    controls.2.1,controls.2.2.2.2.1,?_⟩
  rintro ⟨e,u⟩
  exact Bool.false_ne_true ((u.1 _ _ _ (u.2.2.1 false True.intro)).2)

def noTriangle (e : Because A D) :=
  ∀ x a b c, e x a b → e x b c → ¬e x c a

def ranked (e : Because A D) :=
  ∃ r : D → Nat, ∀ x a b, e x a b → r a < r b

theorem short_loop (m : D) (e : Because A D) (v : via s m e)
    (w : ∃ x, s.holds x s.piety) (ban : noTriangle e) :
    s.piety ≠ s.approved := by
  obtain ⟨x,h⟩ := w
  obtain ⟨a,b⟩ := v.2.2.2 _ h
  have c := v.2.2.1 _ (v.1 _ _ _ b).2
  intro same
  rw [←same] at c
  exact ban _ _ _ _ a b c

theorem repair :
    ranked (chain 2) ∧ noTriangle (chain 2) ∧ ¬noTriangle (chain 0) ∧
    ¬∃ e, via joined 3 e ∧ noTriangle e := by
  have r : ranked (chain 2) := by
    refine ⟨fun i => if i = 0 then 0 else if i = 3 then 1 else if i = 1 then 2 else 3,?_⟩
    rintro _ a b ⟨_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;> decide
  have n : ¬∃ e, via joined 3 e ∧ noTriangle e :=
    fun ⟨e,v,b⟩ => short_loop joined 3 e v ⟨true,rfl⟩ b rfl
  refine ⟨r,?_,fun b => n ⟨_,reroute.1,b⟩,n⟩
  obtain ⟨f,h⟩ := r
  intro x a b c ab bc ca
  exact Nat.lt_irrefl _ (Nat.lt_trans (Nat.lt_trans (h x _ _ ab)
    (h x _ _ bc)) (h x _ _ ca))

/- Only the two motivating links may compose, without chaining into
the grounds for the status. -/
def composeAt (m : D) (e : Because A D) :=
  ∀ x, e x s.piety m → e x m s.love → e x s.piety s.love

theorem inherit (m : D) (e : Because A D) (v : via s m e)
    (c : composeAt s m e) :
    s.Unified e := by
  refine ⟨v.1,v.2.1,?_,v.2.2.1⟩
  intro x h
  exact c x (v.2.2.2 _ h).1 (v.2.2.2 _ h).2

def augmented (x : Bool) (a b : Nat) :=
  chain 2 x a b ∨ (tribute x ∧ a = 0 ∧ b = 1)

theorem recheck :
    via separate 3 augmented ∧ composeAt separate 3 augmented ∧
    separate.Unified augmented ∧ ¬augmented true 0 2 ∧
    ¬∃ e, via joined 3 e ∧ composeAt joined 3 e := by
  have v : via separate 3 augmented := by
    unfold via Scene.Factive Strict Scene.Status separate
    simp [augmented,chain,tribute,arc]
    grind
  have c : composeAt separate 3 augmented := by
    intro x h _
    exact .inr ⟨h.elim And.left And.left,rfl,rfl⟩
  exact ⟨v,c,inherit separate _ _ v c, by simp [augmented,chain,arc],
    fun ⟨_,m,j⟩ => direct.2.2.2 ⟨_,inherit joined _ _ m j⟩⟩

end Exchange

end Philosophy.Arguments.Euthyphro
end
