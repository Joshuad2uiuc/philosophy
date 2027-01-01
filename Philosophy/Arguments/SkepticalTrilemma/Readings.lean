module

public import Philosophy.Arguments.SkepticalTrilemma.Reconstruction

/-!
# Agrippa — The skeptical trilemma

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.SkepticalTrilemma

/-!
## Alternative premises

Does the presence of a circular defense defeat a claim with another independent route?
-/

namespace Alternatives
open Reconstruction
variable {P : Type}
abbrev Options (T : Type) := T → (T → Prop) → Prop
inductive defended (r : Options P) (b : P → Prop) : P → Prop where
  | basic {x} : b x → defended r b x
  | step {x needs} : r x needs → (∀ y, needs y → defended r b y) → defended r b x

-- Each legal non-basic bundle has at least one premise.
def singlePlan (n : P → P → Prop) : Options P :=
  fun x needs => (∃ y, n x y) ∧ needs = n x

theorem unchanged (n : P → P → Prop) (b : P → Prop) (x : P) :
    grounded n b x ↔ defended (singlePlan n) (fun y => leaf n y ∧ b y) x := by
  constructor
  · intro g
    induction g with
    | basic last ok => exact .basic ⟨last,ok⟩
    | infer nonempty _ ih => exact .step ⟨nonempty, rfl⟩ ih
  · intro d
    induction d with
    | basic h => exact .basic h.1 h.2
    | step h _ ih =>
      rw [h.2] at ih
      exact .infer h.1 ih

def blocked (r : Options P) (b group : P → Prop) :=
  ∀ x, group x → ¬ b x ∧ ∀ needs, r x needs → ∃ y, needs y ∧ group y

theorem obstruction_iff (r : Options P) (b : P → Prop) (x : P) :
    ¬ defended r b x ↔ ∃ group, group x ∧ blocked r b group := by
  constructor
  · intro h
    refine ⟨fun y => ¬ defended r b y, h, fun u hu =>
      ⟨fun bu => hu (.basic bu), fun needs rule => ?_⟩⟩
    apply Classical.byContradiction
    intro none
    exact hu (.step rule fun y hy => Classical.byContradiction fun miss => none ⟨y,hy,miss⟩)
  · rintro ⟨group,inside,bad⟩ d
    induction d with
    | @basic z b => exact (bad _ inside).1 b
    | step h _ ih =>
      obtain ⟨y,hy,g⟩ := (bad _ inside).2 _ h
      exact ih y hy g

inductive Item where | pores | emanations | link
open Item
def bases (e l : Prop) : Item → Prop
  | pores => False
  | emanations => e
  | link => l

-- Alternate circular story remains available alongside a two-premise proof.
inductive route : Options Item where
  | out : route pores (fun x => x = emanations ∨ x = link)
  | back : route emanations (fun x => x = pores)
  | loop : route pores (fun x => x = pores)

theorem joint (e l : Prop) : defended route (bases e l) pores ↔ e ∧ l := by
  constructor
  · intro d
    have sound : ∀ x, defended route (bases e l) x →
        (x = pores → e ∧ l) ∧ (x = emanations → e) ∧ (x = link → l) := by
      intro x h
      induction h with
      | @basic z b =>
        cases z <;> simp_all [bases]
      | step rule _ ih =>
        cases rule with
        | out => exact ⟨fun _ => ⟨(ih emanations (.inl rfl)).2.1 rfl,
            (ih link (.inr rfl)).2.2 rfl⟩, by simp⟩
        | back => exact ⟨by simp, fun _ => ((ih pores rfl).1 rfl).1, by simp⟩
        | loop => exact ih pores rfl
    exact (sound _ d).1 rfl
  · rintro ⟨he,hl⟩
    apply defended.step route.out
    rintro _ (rfl|rfl)
    · exact .basic he
    · exact .basic hl

theorem control : ¬ grounded mutualSupport (fun _ => True) Claim.pores ∧
    grounded observe (fun _ => True) Claim.pores ∧
    defended route (bases True True) pores ∧
    ¬ defended route (bases True False) pores ∧ ¬ defended route (bases False True) pores :=
  ⟨borrowed_credit.2.2, (observation_iff _).mpr trivial, (joint _ _).mpr ⟨trivial,trivial⟩,
   fun h => ((joint _ _).mp h).2, fun h => ((joint _ _).mp h).1⟩

def checked (r : Options P) : Options P := fun x needs => r x needs ∧ ∃ y, needs y

theorem empty_test (r : Options P) (x : P) (blank : r x (fun _ => False)) :
    defended r (fun _ => False) x ∧ ¬ defended (checked r) (fun _ => False) x := by
  refine ⟨.step blank (fun _ h => False.elim h), (obstruction_iff _ _ _).mpr ?_⟩
  refine ⟨fun _ => True,trivial,fun _ _ => ⟨id, fun _ h => ?_⟩⟩
  obtain ⟨y,hy⟩ := h.2
  exact ⟨y,hy,trivial⟩

theorem audited : checked route = route := by
  funext x needs
  apply propext
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  cases h with
  | out => exact ⟨link,.inr rfl⟩
  | back => exact ⟨pores,rfl⟩
  | loop => exact ⟨pores,rfl⟩

end Alternatives

/-!
## Boundary case

Can every disputant justify a claim without a common defense?
-/

namespace Boundary
open Reconstruction

variable {P C : Type}
def shared (b : C → P → Prop) (x : P) := ∀ i, b i x

theorem common (i : C) (n : P → P → Prop) (b : C → P → Prop) (x : P) :
    (∀ j, grounded n (b j) x) ↔ grounded n (shared b) x := by
  constructor
  · intro h
    apply construct (grounded_accessible (h i))
    rintro ⟨y,r,l,miss⟩
    apply miss
    intro j
    cases inherited (h j) r with
    | basic _ g => exact g
    | infer e _ => exact (l _ e.choose_spec).elim
  · intro h j
    induction h with
    | basic l g => exact .basic l (g j)
    | infer e _ ih => exact .infer e ih

open Claim
def judge (i : Bool) (p : Claim) := p = emanations ∧ i = true

theorem contested :
    grounded observe (judge true) pores ∧ ¬ grounded observe (judge false) pores ∧
    ¬ grounded observe (shared judge) pores ∧
    ¬ grounded mutualSupport (shared judge) pores := by
  have miss : ¬ grounded observe (judge false) pores :=
    fun g => Bool.noConfusion (((observation_iff _).mp g).2)
  refine ⟨(observation_iff _).mpr ⟨rfl,rfl⟩,miss,
    fun h => miss ((common false _ _ _).mpr h false),?_⟩
  exact failure_iff.mpr (Or.inr (Or.inl borrowed_credit.1))

def route (j : Bool) (x y : Option Bool) := x = none ∧ y = some j
def basis (j : Bool) (x : Option Bool) := x = some j

theorem flexible :
    (∀ i, grounded (route i) (basis i) none) ∧
    ¬ ∃ i, grounded (route i) (shared basis) none := by
  constructor
  · intro i
    refine .infer ⟨some i,rfl,rfl⟩ ?_
    rintro _ ⟨_,rfl⟩
    exact .basic (fun _ h => by cases h.1) rfl
  · rintro ⟨i,h⟩
    apply no_assumption h
    refine ⟨some i,.step .here ⟨rfl,rfl⟩, (fun _ k => by cases k.1),?_⟩
    intro a
    have e : some false = some true := (a false).symm.trans (a true)
    cases e

def explain (x y : Claim) := observe y x
theorem purposes :
    grounded observe (· = emanations) pores ∧
    grounded explain (· = pores) emanations ∧
    (∀ x y, mutualSupport x y ↔ observe x y ∨ explain x y) ∧
    ¬ grounded mutualSupport (fun _ => True) pores := by
  refine ⟨(observation_iff _).mpr rfl,?_,?_,borrowed_credit.2.2⟩
  · refine .infer ⟨pores,rfl,rfl⟩ ?_
    rintro _ ⟨rfl,_⟩
    exact .basic (fun _ k => by cases k.2) rfl
  · intro x y
    cases x <;> cases y <;> simp [mutualSupport,explain,observe]

theorem no_uniform : ¬ ∃ i, ∀ j, grounded (route i) (basis j) none :=
  fun ⟨i,h⟩ => flexible.2 ⟨i,(common false _ _ _).mp h⟩
end Boundary

/-!
## Related arguments

Can a cause learned from an effect subsequently explain it without borrowing the very warrant
in dispute?
-/

namespace Exchange
open Reconstruction

inductive Question where | result | sign | fact | cause | why
  deriving DecidableEq
open Question

structure Loan where
  resultFromWhy : Prop
  signFromFact : Prop
  causeFromWhy : Prop

def plain : Loan := ⟨False,False,False⟩
def needs (l : Loan) : Question → Question → Prop
  | why,y => y = fact ∨ y = cause
  | fact,y => y = result ∨ y = sign
  | result,y => l.resultFromWhy ∧ y = why
  | sign,y => l.signFromFact ∧ y = fact
  | cause,y => l.causeFromWhy ∧ y = why

variable {l : Loan} {b : Question → Prop}

theorem circles :
    cycle (needs l) why ↔ l.resultFromWhy ∨ l.signFromFact ∨ l.causeFromWhy := by
  have f : Reach (needs l) why fact := .step .here (.inl rfl)
  constructor
  · intro h
    by_cases a : l.resultFromWhy
    · exact .inl a
    by_cases c : l.signFromFact
    · exact .inr (.inl c)
    by_cases d : l.causeFromWhy
    · exact .inr (.inr d)
    have g : grounded (needs l) (fun _ => True) why := by
      refine .infer ⟨_,.inl rfl⟩ ?_
      rintro _ (rfl | rfl)
      · refine .infer ⟨_,.inl rfl⟩ ?_
        rintro _ (rfl | rfl)
        · exact .basic (fun _ e => a e.1) trivial
        exact .basic (fun _ e => c e.1) trivial
      exact .basic (fun _ e => d e.1) trivial
    exact False.elim (no_cycle (grounded_accessible g) h)
  rintro (a|c|d)
  · exact ⟨why,fact,.here,.inl rfl,.step (.step .here (.inl rfl)) ⟨a,rfl⟩⟩
  · exact ⟨fact,sign,f,.inr rfl,.step .here ⟨c,rfl⟩⟩
  exact ⟨why,cause,.here,.inr rfl,.step .here ⟨d,rfl⟩⟩

theorem leaf_grant {Q : Type} {r : Q → Q → Prop} {g : Q → Prop} {u v : Q}
    (a : grounded r g u) (p : Reach r u v) (stop : leaf r v) : g v := by
  cases inherited a p with
  | basic _ h => exact h
  | infer ex _ => exact (stop _ ex.choose_spec).elim

theorem account :
    grounded (needs l) b why ↔
    (¬ l.resultFromWhy ∧ ¬ l.signFromFact ∧ ¬ l.causeFromWhy) ∧
    b result ∧ b sign ∧ b cause := by
  constructor
  · intro g
    have safe := no_cycle (grounded_accessible g)
    rw [circles] at safe
    have a : ¬l.resultFromWhy := fun h => safe (.inl h)
    have c : ¬l.signFromFact := fun h => safe (.inr (.inl h))
    have d : ¬l.causeFromWhy := fun h => safe (.inr (.inr h))
    have f := inherited g (show Reach (needs l) why fact from .step .here (.inl rfl))
    exact ⟨⟨a,c,d⟩,leaf_grant f (.step .here (.inl rfl)) (fun _ h => a h.1),
      leaf_grant f (.step .here (.inr rfl)) (fun _ h => c h.1),
      leaf_grant g (.step .here (.inr rfl)) (fun _ h => d h.1)⟩
  rintro ⟨⟨a,c,d⟩,r,s,m⟩
  refine .infer ⟨_,.inl rfl⟩ ?_
  rintro _ (rfl | rfl)
  · refine .infer ⟨_,.inl rfl⟩ ?_
    rintro _ (rfl | rfl)
    · exact .basic (fun _ h => a h.1) r
    exact .basic (fun _ h => c h.1) s
  exact .basic (fun _ h => d h.1) m

theorem acquisition :
    grounded (needs plain) b fact ↔ b result ∧ b sign := by
  constructor
  · exact fun g => ⟨leaf_grant g (.step .here (.inl rfl)) (fun _ k => k.1),
      leaf_grant g (.step .here (.inr rfl)) (fun _ k => k.1)⟩
  rintro ⟨o,s⟩
  refine .infer ⟨_,.inl rfl⟩ ?_
  rintro _ (rfl | rfl)
  · exact .basic (fun _ k => k.1) o
  exact .basic (fun _ k => k.1) s

open Claim

theorem pores (g : Claim → Prop) (rule : b sign) (see : b result ↔ g emanations) :
    (grounded (needs plain) b fact ↔ grounded observe g Claim.pores) ∧
    (grounded (needs plain) b why ↔ grounded observe g Claim.pores ∧ b cause) ∧
    ¬ grounded mutualSupport g Claim.pores := by
  rw [acquisition]
  simp only [account,observation_iff,see,rule,plain,not_false_eq_true,
    true_and,and_true,iff_self]
  exact failure_iff.mpr (.inr (.inl borrowed_credit.1))

theorem causal_only :
    (∃ near steady : Prop, (near → steady) ∧ steady ∧ ¬near) ∧
    ¬ grounded (needs plain) (fun q => q = result ∨ q = cause) fact :=
  ⟨⟨False,True,fun _ => trivial,trivial,id⟩,fun h => (show ¬(sign = result ∨ sign = cause)
    by decide) (acquisition.mp h).2⟩

structure Model where
  near : Bool → Bool
  steady : Bool → Bool
  imposed : Bool → Bool → Bool

def Diagnostic (m : Model) := ∀ i, m.steady i = true → m.near i = true
def Sufficient (m : Model) := ∀ i, m.near i = true → m.steady i = true
def Tracks (m : Model) := ∀ i v, m.imposed i v = v
def Consistent (m : Model) := ∀ i, m.imposed i (m.near i) = m.steady i

def tested (m : Model) : Question → Prop
  | result => m.steady true = true
  | sign => Diagnostic m
  | cause => Tracks m ∧ Consistent m
  | _ => False

theorem learn (m : Model) :
    grounded (needs plain) (tested m) fact → m.near true = true := by
  intro h
  exact (acquisition.mp h).2 _ (acquisition.mp h).1

theorem deduction (m : Model) (h : grounded (needs plain) (tested m) why) :
    m.near true = true ∧ Sufficient m ∧ m.steady true = true := by
  have g := (account.mp h).2.2.2
  have s : Sufficient m := by
    intro i n
    exact (g.2 i).symm.trans ((g.1 _ _).trans n)
  have found := learn m (inherited h (.step .here (.inl rfl)))
  exact ⟨found,s,s _ found⟩

def depend : Model := ⟨id,id,fun _ v => v⟩
def common : Model := ⟨id,id,fun i _ => i⟩

theorem agreement :
    (∀ i, depend.steady i = common.steady i ∧ depend.near i = common.near i) ∧
    Consistent depend ∧ Consistent common ∧
    Diagnostic depend ∧ Diagnostic common ∧ Sufficient depend ∧ Sufficient common ∧
    grounded (needs plain) (tested depend) fact ∧
    grounded (needs plain) (tested common) fact ∧
    grounded (needs plain) (tested depend) why ∧
    ¬ grounded (needs plain) (tested common) why := by
  exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl,fun _ => rfl,fun _ => id,fun _ => id,
    fun _ => id,fun _ => id,acquisition.mpr ⟨rfl,fun _ => id⟩,
    acquisition.mpr ⟨rfl,fun _ => id⟩,
    account.mpr ⟨⟨id,id,id⟩,rfl,fun _ => id,fun _ _ => rfl,fun _ => rfl⟩,
    fun h => Bool.noConfusion ((account.mp h).2.2.2.1 false true)⟩

theorem changed :
    (∃ m, Consistent m ∧ m.steady true = true ∧ m.near true = true ∧
      Sufficient m ∧ ¬ Diagnostic m ∧ ¬ grounded (needs plain) (tested m) fact) ∧
    ¬ grounded (needs ⟨False,True,False⟩) (tested depend) why ∧
    ¬ grounded (needs ⟨True,False,False⟩) (tested depend) why ∧
    ¬ grounded (needs ⟨False,False,True⟩) (tested depend) why := by
  let m : Model := ⟨id,fun _ => true,fun _ _ => true⟩
  have n : ¬ Diagnostic m := fun h => Bool.noConfusion (h false rfl)
  exact ⟨⟨m,fun _ => rfl,rfl,rfl,fun _ _ => rfl,n,fun h => n (acquisition.mp h).2⟩,
    fun h => (account.mp h).1.2.1 trivial,fun h => (account.mp h).1.1 trivial,
    fun h => (account.mp h).1.2.2 trivial⟩

/- Replace the immediate warrant for the diagnostic generalization
by a demand for credentials. Preserve the observation and causal test. -/
variable {P : Type} (r : P → P → Prop) (g : P → Prop) (u : P)
def ask : Sum Question P → Sum Question P → Prop
  | .inl sign, .inr k => k = u
  | .inl x, .inl y => needs plain x y
  | .inr j, .inr k => r j k
  | _,_ => False

def license (b : Question → Prop) : Sum Question P → Prop
  | .inl j => b j
  | .inr k => g k

open Sum

theorem equivalent (k : P) :
    grounded (ask r u) (license g b) (inr k) ↔ grounded r g k := by
  constructor
  · intro h
    generalize eq : (inr k : Sum Question P) = x at h
    induction h generalizing k with
    | basic no ok =>
      cases eq
      exact .basic (fun j e => no (inr j) e) ok
    | infer some _ ih =>
      cases eq
      obtain ⟨j,h⟩ := some
      cases j with
      | inl => exact False.elim h
      | inr j => exact .infer ⟨j,h⟩ (fun v e => ih (inr v) e _ rfl)
  intro h
  induction h with
  | basic no ok =>
    exact .basic (by rintro (v|v); exact id; exact no v) ok
  | infer some _ ih =>
    refine .infer ⟨inr some.choose,some.choose_spec⟩ ?_
    rintro (v|v) e
    · exact False.elim e
    exact ih _ e

theorem challenge :
    grounded (ask r u) (license g b) (inl why) ↔
    b result ∧ b cause ∧ grounded r g u := by
  constructor
  · intro h
    have f := inherited h
      (show Reach (ask r u) (inl why) (inl fact) from .step .here (.inl rfl))
    refine ⟨leaf_grant (v := inl result) f (.step .here (show ask r u (inl fact) (inl result) from .inl rfl)) ?_,
      leaf_grant (v := inl cause) h (.step .here (show ask r u (inl why) (inl cause) from .inr rfl)) ?_,
      (equivalent r g u (b := b) _).mp (inherited f
        (.step (.step .here (show ask r u (inl fact) (inl sign) from .inr rfl)) rfl))⟩
    · rintro (v|v) e; exact e.1; exact e
    rintro (v|v) e; exact e.1; exact e
  rintro ⟨a,c,j⟩
  have key : grounded (ask r u) (license g b) (inl sign) := by
    refine .infer ⟨inr u,rfl⟩ ?_
    rintro (v|v) h
    · exact h.1.elim
    change v = u at h
    subst v
    exact (equivalent ..).mpr j
  have f : grounded (ask r u) (license g b) (inl fact) := by
    refine .infer ⟨inl result,.inl rfl⟩ ?_
    rintro (v|v) h
    · rcases h with rfl | rfl
      · exact .basic (by rintro (v|v) e; exact e.1; exact e) a
      exact key
    exact h.elim
  refine .infer ⟨inl fact,.inl rfl⟩ ?_
  rintro (v|v) h
  · rcases h with rfl | rfl
    · exact f
    exact .basic (by rintro (v|v) e; exact e.1; exact e) c
  exact h.elim

def finish (i j : Nat) := i = 0 ∧ j = 1
def repeatSelf (i j : Nat) := i = j

theorem arrives : Reach (ask r u) (inl why) (inr u) :=
  .step (.step (.step .here (show ask r u (inl why) (inl fact) from .inl rfl))
    (show ask r u (inl fact) (inl sign) from .inr rfl)) rfl

theorem certificate (g : Nat → Prop) :
    grounded (ask finish 0) (license g (tested depend)) (inl why) ↔ g 1 := by
  rw [challenge]
  have last : leaf finish 1 := fun _ k => Nat.noConfusion k.1
  constructor
  · exact fun h => leaf_grant h.2.2 (.step .here ⟨rfl,rfl⟩) last
  intro h
  refine ⟨rfl,⟨fun _ _ => rfl,fun _ => rfl⟩,.infer ⟨1,rfl,rfl⟩ ?_⟩
  rintro _ ⟨_,rfl⟩
  exact .basic last h

def demand : Nat → Sum Question Nat
  | 0 => inl why
  | 1 => inl fact
  | 2 => inl sign
  | n+3 => inr n

def index : Sum Question Nat → Nat
  | inl why => 0
  | inl fact => 1
  | inl _ => 2
  | inr n => n+3

theorem challenges :
    grounded (ask finish 0) (license (· = 1) (tested depend)) (inl why) ∧
    assumptionAt (ask finish 0) (license (· = 0) (tested depend)) (inl why) ∧
    cycle (ask repeatSelf 0) (inl why) ∧
    regress (ask Reconstruction.next 0) (inl why) := by
  refine ⟨(certificate _).mpr rfl, ⟨inr 1,.step (arrives ..) ⟨rfl,rfl⟩,?_,by
    change 1 ≠ (0 : Nat); decide⟩,
    ⟨inr 0,inr 0,arrives ..,rfl,.here⟩,⟨demand,⟨rfl,?_⟩,?_⟩⟩
  · rintro (v|v) h
    · exact h
    exact Nat.noConfusion h.1
  · intro n
    match n with
    | 0 => exact .inl rfl
    | 1 => exact .inr rfl
    | 2 => exact rfl
    | _+3 => exact rfl
  have e : ∀ n, index (demand n) = n := by
    intro n
    match n with
    | 0 | 1 | 2 | _+3 => rfl
  intro i j lt eq
  exact Nat.ne_of_lt lt ((e i).symm.trans ((congrArg index eq).trans (e j)))

theorem ruling (g : Nat → Prop) :
    ¬grounded (ask finish 0) (license (· = 0) (tested depend)) (inl why) ∧
    ¬grounded (ask repeatSelf 0) (license g (tested depend)) (inl why) ∧
    ¬grounded (ask Reconstruction.next 0) (license g (tested depend)) (inl why) :=
  ⟨failure_iff.mpr (.inl challenges.2.1),failure_iff.mpr (.inr (.inl challenges.2.2.1)),
    failure_iff.mpr (.inr (.inr challenges.2.2.2))⟩

theorem sound (m : Model) (certifies : grounded r g u → Diagnostic m)
    (h : grounded (ask r u) (license g (tested m)) (inl why)) :
    grounded (needs plain) (tested m) why ∧ m.near true = true := by
  obtain ⟨a,c,s⟩ := (challenge ..).mp h
  exact ⟨account.mpr ⟨⟨id,id,id⟩,a,certifies s,c⟩,certifies s _ a⟩

/-- A causal test of sufficiency alone also allows the effect to have
another source. A rubber stamp can credit a false diagnostic in that case. -/
def background : Model := ⟨fun _ => false,fun _ => true,fun _ _ => true⟩

theorem stamp :
    grounded (ask finish 0) (license (· = 1) (tested background)) (inl sign) ∧
    ¬ Diagnostic background ∧ background.steady true = true ∧
    background.near true = false ∧ Sufficient background ∧
    ¬ grounded (needs plain) (tested background) fact := by
  have n : ¬Diagnostic background := fun h => Bool.noConfusion (h true rfl)
  refine ⟨?_,n,rfl,rfl,fun _ _ => rfl, fun h => n (acquisition.mp h).2⟩
  have g := (challenge finish (· = 1) 0).mp ((certificate _).mpr rfl)
  refine .infer ⟨inr 0,rfl⟩ ?_
  rintro (v|v) h
  · exact h.1.elim
  change v = 0 at h
  subst v
  exact (equivalent ..).mpr g.2.2

theorem false_premise :
    grounded (ask finish 0) (license (· = 1) (tested background)) (inl fact) ∧
    background.near true = false ∧
    ¬ grounded (ask finish 0) (license (· = 1) (tested background)) (inl why) := by
  refine ⟨.infer ⟨inl result,.inl rfl⟩ ?_,rfl,?_⟩
  · rintro (v|v) h
    · rcases h with rfl | rfl
      · exact .basic (by rintro (v|v) e; exact e.1; exact e) rfl
      exact stamp.1
    exact h.elim
  intro h
  exact Bool.noConfusion (((challenge ..).mp h).2.1.1 true false)

theorem full (m : Model) (h : grounded (ask r u) (license g (tested m)) (inl why)) :
    Diagnostic m ∧ grounded (needs plain) (tested m) why ∧ m.near true = true := by
  have c := ((challenge ..).mp h).2.1
  have d : Diagnostic m := fun i e => ((c.1 _ _).symm.trans (c.2 i)).trans e
  exact ⟨d,sound r g u m (fun _ => d) h⟩

theorem lacks_grant :
    Diagnostic depend ∧ tested depend cause ∧
    ¬ grounded (needs plain) (fun q => tested depend q ∧ q ≠ sign) why ∧
    ¬ grounded (ask finish 0) (license (· = 0) (tested depend)) (inl why) :=
  ⟨fun _ => id,⟨fun _ _ => rfl,fun _ => rfl⟩,
    fun h => (account.mp h).2.2.1.2 rfl,(ruling (fun _ => True)).1⟩

end Exchange

end Philosophy.Arguments.SkepticalTrilemma
end
