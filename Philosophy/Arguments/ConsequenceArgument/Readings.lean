module

public import Philosophy.Arguments.ConsequenceArgument.Reconstruction

/-!
# Van Inwagen — The consequence argument

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ConsequenceArgument

/-!
## Alternative premises

Must each act settle either the past or the laws for their consequences to be beyond anyone’s
control?
-/

namespace Alternatives
open Reconstruction
variable {W I A : Type}

def Decides (m : Menu W I A) (i : I) (a : A) (p : Region W) :=
  m.Would i a p ∨ m.Would i a (neg p)

def Local (m : Menu W I A) (p l : Region W) :=
  ∀ i a, m.available i a → Decides m i a p ∨ Decides m i a l

theorem local_transfer (m : Menu W I A) (p l q : Region W)
    (d : Determines p l q) (hp : m.CounterN p) (hl : m.CounterN l)
    (lock : Local m p l) : m.CounterN q := by
  refine ⟨d _ ⟨hp.1, hl.1⟩, ?_⟩
  rintro ⟨i, a, ok, no⟩
  rcases lock i a ok with (yes | bad) | (yes | bad)
  · exact hl.2 ⟨i, a, ok, fun v h t => no v h (d v ⟨yes v h, t⟩)⟩
  · exact hp.2 ⟨i, a, ok, bad⟩
  · exact hp.2 ⟨i, a, ok, fun v h t => no v h (d v ⟨t, yes v h⟩)⟩
  · exact hl.2 ⟨i, a, ok, bad⟩

def Joint (m : Menu W I A) (p l : Region W) :=
  ∀ i b, m.available i b → ∃ w, m.outcomes i b w ∧ p w ∧ l w

theorem joint_iff (m : Menu W I A) (p l : Region W)
    (hp : p m.actual) (hl : l m.actual) :
    (∀ q, Determines p l q → m.CounterN q) ↔ Joint m p l := by
  constructor
  · intro transfer i b ok
    have h := (m.counter_iff_original _).mp (transfer (both p l) (fun _ t => t))
    exact h.2 i (m.outcomes i b) (.inr ⟨b, ok, fun _ t => t⟩)
  · intro joint q d
    refine ⟨d _ ⟨hp, hl⟩, ?_⟩
    rintro ⟨i, b, ok, no⟩
    obtain ⟨v, hv, t⟩ := joint i b ok
    exact no v hv (d v t)

theorem full_collapse (m : Menu W I A) (p l : Region W)
    (d : DeterminismAt m.actual p l) (j : Joint m p l)
    (i : I) (r : Region W) (h : m.asFrame.Exact i r) :
    ∀ v, r v → v = m.actual := by
  have actual : r m.actual := by
    rcases h.1 with hr | ⟨b, ok, sub⟩
    · exact hr
    obtain ⟨v, hv, pv, lv⟩ := j i b ok
    exact (determinism_iff_unique _ _ _).mp d v pv lv ▸ sub v hv
  exact h.2 (point m.actual) (.inl rfl)
    (fun v hv => (show v = m.actual from hv).symm ▸ actual)

theorem disjoint_act (m : Menu W I A) (p l : Region W)
    (d : DeterminismAt m.actual p l) (i : I) (b : A)
    (ok : m.available i b) (away : ¬m.outcomes i b m.actual) :
    Determines p l (point m.actual) ∧ ¬m.CounterN (point m.actual) := by
  refine ⟨d _ rfl, fun fixed => fixed.2 ⟨i, b, ok, ?_⟩⟩
  intro v hv hit
  exact away ((show v = m.actual from hit) ▸ hv)

open Independence

def crossed : Menu H Unit Bool where
  actual := a
  slot := ()
  available := fun _ _ => True
  outcomes := fun _ b => pair keep (if b then varyP else varyL)
  succeeds := fun _ _ _ => ⟨keep, .inl rfl⟩

theorem rotating : Local crossed past laws ∧ crossed.CounterN past ∧
    crossed.CounterN laws ∧ crossed.CounterN action ∧
    ¬crossed.EveryAct past ∧ ¬crossed.EveryAct laws ∧ ¬Beta crossed.CounterN := by
  have fixed (p : Region H) (ha : p a) (hk : p keep) : crossed.CounterN p := by
    refine ⟨ha, ?_⟩
    rintro ⟨i, b, _, no⟩
    exact no keep (.inl rfl) hk
  have hp := fixed past rfl rfl
  have hl := fixed laws rfl rfl
  have lock : Local crossed past laws := by
    intro i b _
    cases b
    · left; left; intro v h
      change v = keep ∨ v = varyL at h
      rcases h with rfl | rfl <;> rfl
    · right; left; intro v h
      change v = keep ∨ v = varyP at h
      rcases h with rfl | rfl <;> rfl
  refine ⟨lock, hp, hl, local_transfer _ _ _ _ independent.1 hp hl lock,
    fun h => Bool.noConfusion (h.2 () true trivial varyP (.inr rfl)),
    fun h => Bool.noConfusion (h.2 () false trivial varyL (.inr rfl)), ?_⟩
  intro beta
  have hk : crossed.CounterN (neg (point keep)) := by
    refine ⟨by change a ≠ keep; decide, ?_⟩
    rintro ⟨i, b, _, no⟩
    cases b
    · exact no varyL (.inr rfl) (by change varyL ≠ keep; decide)
    · exact no varyP (.inr rfl) (by change varyP ≠ keep; decide)
  have joint := agglomerate_from_rules
    (fun p h => fixed p (h a) (h keep)) beta _ _ hk (fixed action rfl rfl)
  apply joint.2
  refine ⟨(), true, trivial, ?_⟩
  intro v hv t
  change v = keep ∨ v = varyP at hv
  rcases hv with rfl | rfl
  · exact t.1 rfl
  · exact Bool.noConfusion t.2

def triple : Region H := either (point keep) (pair varyP varyL)

def choices (extra : Bool) : Menu H Unit Bool where
  actual := a
  slot := ()
  available := fun _ b => b = false ∨ extra = true
  outcomes := fun _ b => if b then pair varyP varyL else triple
  succeeds := by
    intro i b _
    cases b
    · exact ⟨keep, .inl rfl⟩
    · exact ⟨varyP, .inl rfl⟩

theorem three_outcomes : (choices false).asFrame.Exact () triple ∧
    ¬Local (choices false) past laws ∧ Joint (choices false) past laws ∧
    (∀ q, Determines past laws q → (choices false).CounterN q) ∧
    ¬DeterminismAt a past laws ∧ ¬(choices false).asFrame.Revised action := by
  have ex : (choices false).asFrame.Exact () triple := by
    refine ⟨.inr ⟨false, .inl rfl, fun _ h => h⟩, ?_⟩
    intro r hr sub
    rcases hr with ha | ⟨b, hb, out⟩
    · have n : ¬triple a := by
        change ¬(a = keep ∨ a = varyP ∨ a = varyL)
        decide
      exact False.elim (n (sub a ha))
    · have e : b = false := hb.resolve_right (by decide)
      subst b
      exact out
  have j : Joint (choices false) past laws := by
    intro i b hb
    have e : b = false := hb.resolve_right (by decide)
    subst b
    exact ⟨keep, .inl rfl, rfl, rfl⟩
  refine ⟨ex, ?_, j, (joint_iff (choices false) past laws rfl rfl).mpr j,
    fun d => (by decide : keep ≠ a) ((determinism_iff_unique _ _ _).mp d keep rfl rfl),
    fun h => Bool.noConfusion (h.2 () triple ex varyP (.inr (.inl rfl)))⟩
  intro lock
  rcases lock () false (.inl rfl) with (x | x) | (x | x)
  · exact Bool.noConfusion (x varyP (.inr (.inl rfl)))
  · exact x keep (.inl rfl) rfl
  · exact Bool.noConfusion (x varyL (.inr (.inr rfl)))
  · exact x keep (.inl rfl) rfl

theorem added_act : (choices true).CounterN past ∧ (choices true).CounterN laws ∧
    Determines past laws action ∧ ¬(choices true).CounterN action ∧
    ¬Joint (choices true) past laws := by
  have fail : ¬(choices true).CounterN action := by
    intro h
    apply h.2
    refine ⟨(), true, .inr rfl, ?_⟩
    intro v hv act
    change v = varyP ∨ v = varyL at hv
    rcases hv with rfl | rfl <;> exact Bool.noConfusion act
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, independent.1, fail,
    fun j => fail ((joint_iff (choices true) past laws rfl rfl).mpr j action independent.1)⟩
  · rintro ⟨i, b, _, no⟩
    cases b
    · exact no keep (.inl rfl) rfl
    · exact no varyL (.inr rfl) rfl
  · rintro ⟨i, b, _, no⟩
    cases b
    · exact no keep (.inl rfl) rfl
    · exact no varyP (.inl rfl) rfl

end Alternatives

/-!
## Boundary case

If every available way of raising a hand involves an earlier violation, can the person
therefore break a law?
-/

namespace Boundary
open Reconstruction

inductive World where
  | actual
  | lift (i : Bool)
  | lawful
  | undone (i : Bool)
  deriving DecidableEq
open World

def H : Region World := fun w => w ≠ lawful
def L : Region World := fun w => w = actual ∨ w = lawful
def P : Region World := fun w => w = actual ∨ ∃ i, w = undone i
def menu := fork actual (lift false) (lift true)
def offered : Region World := pair (lift false) (lift true)

inductive Scene where
  | prior
  | concurrent
  | self
  | effect
  deriving DecidableEq
open Scene

inductive Event where
  | hand
  | breach (i : Bool)
  | undo (i : Bool)
  deriving DecidableEq
open Event

-- The self-violating movement is more specific than an ordinary lift.
def occurs (s : Scene) : Event → Region World
  | hand => fun w => (∃ i, w = lift i) ∨ (s ≠ self ∧ w = lawful)
  | breach i => fun w => (s ≠ self ∧ w = lift i) ∨ (s = prior ∧ w = undone i)
  | undo i => fun w => s = prior ∧ w = undone i

def causes (s : Scene) : Event → Prop
  | breach _ => s = effect
  | _ => False

def timely (s : Scene) : Event → Prop
  | breach _ => s ≠ prior
  | _ => True

def strong (s : Scene) (e : Event) := e = hand ∨ causes s e
def weak (_ : Scene) (_ : Event) := True
abbrev Test := Scene → Event → Prop

def falsifies (s : Scene) (e : Event) (q : Region World) :=
  Box (implies (occurs s e) (neg q))
def power (m : Test) (s : Scene) (q : Region World) :=
  ∀ i, ∃ e, m s e ∧ occurs s e (lift i) ∧ falsifies s e q
def N (m : Test) (s : Scene) : Operator World :=
  fun q => q actual ∧ ¬power m s q

theorem opportunity :
    DeterminismAt actual H L ∧ menu.Exact () offered ∧
    (∀ i, ¬menu.Can (point (lift i))) ∧
    menu.Revised H ∧ menu.Revised (implies L P) ∧ ¬menu.Revised L ∧ ¬menu.Revised P := by
  have test := fun q => fork_revised (by decide : actual ≠ lift false)
    (by decide : actual ≠ lift true) q
  refine ⟨(determinism_iff_unique _ _ _).mpr ?_, fork_exact_pair (by decide) (by decide), ?_,
    (test _).mpr ⟨by simp [H], by simp [H], by simp [H]⟩, (test _).mpr ?_, ?_, ?_⟩
  · intro w hp hl
    exact hl.elim id (fun h => False.elim (hp h))
  · rintro i ⟨_, h | ⟨h,k⟩⟩
    · cases h
    · cases h
      cases k
  · exact ⟨fun _ => .inl rfl, fun h => False.elim (by cases h <;> contradiction),
      fun h => False.elim (by cases h <;> contradiction)⟩
  · intro h
    have k := ((test _).mp h).2.1
    cases k <;> contradiction
  · intro h
    rcases ((test _).mp h).2.1 with h | ⟨_,h⟩ <;> contradiction

theorem strict (s : Scene) : falsifies s hand L ↔ s = self := by
  constructor
  · intro h
    exact Classical.byContradiction (fun hs => h lawful (.inr ⟨hs, rfl⟩) (.inr rfl))
  · rintro rfl w (⟨i, rfl⟩ | ⟨bad,_⟩) hl
    · cases hl <;> contradiction
    · exact bad rfl

theorem law_test (s : Scene) (m : Test) :
    power m s L ↔ (m s hand ∧ s = self) ∨ (s ≠ self ∧ ∀ i, m s (breach i)) := by
  constructor
  · intro h
    by_cases hs : s = self
    · obtain ⟨e, hm, ho, _⟩ := h false
      exact .inl ⟨by cases e <;> simp_all [occurs], hs⟩
    · refine .inr ⟨hs, fun i => ?_⟩
      obtain ⟨e, hm, ho, hf⟩ := h i
      cases e with
      | hand => exact False.elim (hs ((strict s).mp hf))
      | breach j =>
        rcases ho with ⟨_,hij⟩ | ⟨_,hij⟩ <;> cases hij
        exact hm
      | undo j => cases ho.2
  · rintro (⟨hm, hs⟩ | ⟨hs,hm⟩) i
    · exact ⟨hand, hm, .inl ⟨i,rfl⟩, (strict s).mpr hs⟩
    · refine ⟨breach i, hm i, .inl ⟨hs,rfl⟩, ?_⟩
      rintro w (⟨_,rfl⟩ | ⟨_,rfl⟩) hl <;> cases hl <;> contradiction

theorem timing (s : Scene) : power timely s L ↔ s ≠ prior := by
  rw [law_test]
  cases s <;> simp [timely]

theorem production (s : Scene) : power causes s L ↔ s = effect := by
  rw [law_test]
  cases s <;> simp [causes]

theorem attribution (s : Scene) : power strong s L ↔ s = self ∨ s = effect := by
  rw [law_test]
  cases s <;> simp [strong, causes]

theorem simultaneous :
    power timely concurrent L ∧ power timely self L ∧
    ¬power causes concurrent L ∧ ¬power causes self L ∧
    ¬power strong concurrent L ∧ power strong self L ∧ power strong effect L := by
  simp [timing, production, attribution]

theorem retains (m : Test) (s : Scene) (q : Region World) (h : menu.Revised q) :
    N m s q := by
  refine ⟨h.1, fun f => ?_⟩
  obtain ⟨e, _, ho, hf⟩ := f false
  exact hf _ ho (h.2 () offered opportunity.2.1 _ (.inl rfl))

theorem hand_power (m : Test) (s : Scene) (hm : m s hand) :
    power m s P ∧ power m s (both H L) := by
  have h : power m s P := by
    intro i
    refine ⟨hand, hm, .inl ⟨i,rfl⟩, ?_⟩
    rintro w (⟨j,rfl⟩ | ⟨_,rfl⟩) (h | ⟨_,h⟩) <;> contradiction
  refine ⟨h, fun i => ?_⟩
  obtain ⟨e, he, ho, hf⟩ := h i
  exact ⟨e, he, ho, fun w hw hp => hf w hw (opportunity.1 P (.inl rfl) w hp)⟩

theorem return_to_law (s : Scene) (m : Test) (hm : m s hand) :
    N m s H ∧ N m s (implies L P) ∧ ¬ N m s P ∧
    ((power m s (both H L) → power m s L) ↔
      (N m s L → N m s (implies L P) → N m s P)) := by
  have hist := retains m s H opportunity.2.2.2.1
  have cond := retains m s _ opportunity.2.2.2.2.1
  obtain ⟨hp,hj⟩ := hand_power m s hm
  have noP : ¬ N m s P := fun n => n.2 hp
  exact ⟨hist,cond,noP,fun f n _ => False.elim (n.2 (f hj)),
    fun f _ => Classical.byContradiction (fun h => noP (f ⟨.inl rfl,h⟩ cond))⟩

theorem loss (s : Scene) :
    ¬ N weak s L ∧ (N strong s L ↔ s = prior ∨ s = concurrent) ∧
    ((s = prior ∨ s = concurrent) → ¬ Beta (N strong s)) := by
  have bad : power weak s L := by rw [law_test]; cases s <;> simp [weak]
  have good : N strong s L ↔ s = prior ∨ s = concurrent := by
    unfold N
    rw [attribution]
    cases s <;> simp [L]
  obtain ⟨_,cond,noP,_⟩ := return_to_law s strong (.inl rfl)
  exact ⟨fun h => h.2 bad, good, fun h b => noP (b L P (good.mpr h) cond)⟩

theorem token_scope :
    power weak prior L ∧
    ¬ (∃ e, falsifies prior e L ∧ ∀ i, occurs prior e (lift i)) ∧
    (∀ i, P (undone i) ∧ occurs prior (breach i) (undone i) ∧
      occurs prior (undo i) (undone i) ∧ ¬occurs prior hand (undone i)) := by
  refine ⟨(law_test _ _).mpr (.inr ⟨by decide, fun _ => trivial⟩), ?_, ?_⟩
  · rintro ⟨e, hf, ho⟩
    have a := ho false
    have b := ho true
    cases e with
    | hand => cases (strict prior).mp hf
    | breach i => simp [occurs] at a b; simp [a] at b
    | undo i => cases a.2
  · intro i
    exact ⟨.inr ⟨i,rfl⟩, .inr ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, by simp [occurs]⟩

end Boundary

/-!
## Related arguments

Can Gustafsson’s mixed transfer use van Inwagen’s revised fixedness as its strong premise?
-/

namespace Exchange

open Reconstruction
variable {W I A : Type}

def Mixed (M N : Operator W) :=
  (∀ p q, M (implies p q) → N p → N q) ∧
  (∀ p q, N (implies p q) → M p → N q)

theorem argument {M N : Operator W} (alpha : Alpha M) (beta : Mixed M N)
    (past laws p : Region W) (det : Determines past laws p)
    (one : (N past ∧ M laws) ∨ (N laws ∧ M past)) : N p := by
  rcases one with ⟨h,l⟩ | ⟨l,h⟩
  · exact beta.2 _ _ (beta.1 _ _ (alpha _ (exportation _ _ _ det)) h) l
  · have flip : Determines laws past p := fun w d => det w ⟨d.2,d.1⟩
    exact beta.2 _ _ (beta.1 _ _ (alpha _ (exportation _ _ _ flip)) l) h

theorem by_act (m : Menu W I A) :
    Mixed m.EveryAct m.CounterN := by
  constructor
  · rintro p q a b
    refine ⟨a.1 b.1,?_⟩
    rintro ⟨i,x,h,k⟩
    exact b.2 ⟨i,x,h,fun v hv vp => k v hv (a.2 i x h v hv vp)⟩
  · rintro p q a b
    refine ⟨a.1 b.1,?_⟩
    rintro ⟨i,x,h,k⟩
    exact a.2 ⟨i,x,h,fun v hv imp => k v hv (imp (b.2 i x h v hv))⟩

variable (f : Frame W I)
def refines := ∀ r, f.Can r → f.Can (both r f.Core)

theorem criterion : Mixed f.Revised f.Original ↔ refines f := by
  constructor
  · intro mix r can
    apply Classical.byContradiction
    intro no
    have conditional : f.Original (implies f.Core (neg r)) := by
      apply (f.original_iff_no_escape _).mpr
      rintro ⟨i,ai⟩
      exact no ⟨i, f.larger i _ _ ai (by
        intro w hw
        unfold neg implies at hw
        exact ⟨Classical.byContradiction fun h => hw (fun _ => h),
          Classical.byContradiction fun h => hw (fun z => (h z).elim)⟩)⟩
    have h := mix.2 _ _ conditional ((f.revised_iff_core _).mpr (fun _ h => h))
    obtain ⟨i,a⟩ := can
    obtain ⟨_,u,v⟩ := h.2 _ _ a
    exact v u
  · intro cut
    constructor
    · intro p q a b
      refine ⟨a.1 b.1,fun i r hr => ?_⟩
      obtain ⟨j,hj⟩ := cut _ ⟨i,hr⟩
      obtain ⟨w,⟨rw,cw⟩,pw⟩ := b.2 j _ hj
      exact ⟨w,rw,(f.revised_iff_core _).mp a w cw pw⟩
    · intro p q a b
      refine ⟨a.1 b.1,fun i r hr => ?_⟩
      obtain ⟨j,hj⟩ := cut _ ⟨i,hr⟩
      obtain ⟨w,⟨rw,cw⟩,imp⟩ := a.2 j _ hj
      exact ⟨w,rw,imp ((f.revised_iff_core _).mp b w cw)⟩

theorem finite_repair (cover : f.Covered) :
    Mixed f.Revised f.Original := by
  apply (criterion _).mpr
  rintro r ⟨i,a⟩
  obtain ⟨s,hs,sub⟩ := cover i _ a
  exact ⟨i,f.larger i _ _ hs.1 (fun v h => ⟨sub _ h,.inr ⟨i,s,hs,h⟩⟩)⟩

open Coin

theorem tests :
    ¬Beta model.Original ∧ Mixed model.Revised model.Original ∧
    ¬model.Original untossed ∧ ¬model.Revised noHeads ∧ ¬ model.Revised noTails ∧
    Mixed Menu.nested.asFrame.Revised Menu.nested.asFrame.Original ∧
    Menu.nested.asFrame.Revised noTails ∧ ¬Menu.nested.EveryAct noTails :=
  ⟨rules.2.2.2,finite_repair _ revision_cost.1,mckay_johnson.2.2,revision_cost.2.2.1,
    revision_cost.2.2.2,finite_repair _ Menu.nested_case.1,Menu.nested_case.2.1,
    Menu.nested_case.2.2.1⟩

theorem baseline (w : Switch.History) :
    let g := Switch.model w
    DeterminismAt w (Switch.past w) (Switch.laws w) ∧
    g.Original (Switch.past w) ∧ g.Original (Switch.laws w) ∧
    ¬g.Original (Switch.outcome w) ∧
    (g.Revised (Switch.past w) → g.Revised (Switch.laws w) →
     g.Revised (Switch.outcome w)) := by
  obtain ⟨h,d,_,_,p,_,l,n⟩ := Switch.last_step_fails w
  exact ⟨h,p,l,n,seven_lines (Switch.model w).revised_alpha
    (Switch.model w).revised_beta _ _ _ d⟩

theorem full (h l : Region W) (det : DeterminismAt f.actual h l)
    (strong : f.Revised h) (weak : f.Original l) :
    f.Revised (point f.actual) ∧ f.InfiniteSeries ∧
    ((∀ p, f.Revised p → f.Original p) ↔ f.Original (point f.actual)) := by
  have here : f.Revised (point f.actual) := by
    refine ⟨rfl, fun i r e => ?_⟩
    obtain ⟨v,hv,lv⟩ := weak.2 i r e.1
    have eq := (determinism_iff_unique _ _ _).mp det v (strong.2 i _ e v hv) lv
    exact e.2 _ (f.exact_actual i).1
      (fun w hw => (show w = f.actual from hw).symm ▸ (eq ▸ hv : r f.actual))
  have collapse : ∀ p, f.Revised p ↔ p f.actual :=
    fun _ => ⟨And.left,fun a => ⟨a, fun i r e v hv =>
      (show v = f.actual from here.2 i r e v hv).symm ▸ a⟩⟩
  refine ⟨here, f.baker_iff.mpr collapse, fun b => b _ here, ?_⟩
  intro actual p rp
  exact f.original_closure _ _ actual
    (fun v h => (show v = f.actual from h).symm ▸ rp.1)

theorem bottomless :
    let g := NoMinimum.tails
    let p := point (0 : Nat)
    let l : Region Nat := fun _ => True
    DeterminismAt 0 p l ∧ g.Revised p ∧ g.Original l ∧
    g.Revised (implies l p) ∧ ¬g.Original p ∧ ¬Mixed g.Revised g.Original := by
  let g := NoMinimum.tails
  have det : DeterminismAt 0 (point 0) (fun _ => True) :=
    (determinism_iff_unique _ _ _).mpr (fun _ h _ => h)
  have l := g.original_alpha (fun _ => True) (fun _ => trivial)
  have s := NoMinimum.only_actual
  have n := NoMinimum.fails.2.2.1
  exact ⟨det,s,l,⟨fun _ => rfl,fun i r e v hv _ => s.2 i r e v hv⟩,n,
    fun mix => n (argument g.revised_alpha mix _ _ _ (det _ rfl) (.inr ⟨l,s⟩))⟩

def fringe : Frame Nat Unit where
  actual := 0
  slot := ()
  access _ r := r 0 ∨ r 1 ∧ (r 2 ∨ ∃ k, ∀ v, k ≤ v → r v)
  here _ _ h := .inl h
  possible _ _ h := h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h.1⟩)
  larger := by
    rintro _ _ _ (h|⟨b,u|⟨k,t⟩⟩) s
    · exact .inl (s _ h)
    · exact .inr ⟨s _ b,.inl (s _ u)⟩
    · exact .inr ⟨s _ b,.inr ⟨k,fun v hv => s _ (t v hv)⟩⟩

def history : Region Nat := fun v => v ≤ 2
def law : Region Nat := fun v => v ≠ 1

theorem branch :
    fringe.Exact () (pair 1 2) ∧ fringe.Revised history ∧
    fringe.Original law ∧ ¬fringe.InfiniteSeries := by
  have exactPair : fringe.Exact () (pair 1 2) := by
    refine ⟨.inr ⟨.inl rfl,.inl (.inr rfl)⟩,?_⟩
    rintro s (a|⟨b,u|⟨k,t⟩⟩) sub
    · have h := sub _ a
      simp [pair,either,point] at h
    · rintro v (e|e)
      · exact (show v = 1 from e).symm ▸ b
      · exact (show v = 2 from e).symm ▸ u
    · have h := sub _ (t (k+3) (by omega))
      unfold pair either point at h
      omega
  refine ⟨exactPair,⟨Nat.zero_le 2,?_⟩,⟨(by decide : (0:Nat) ≠ 1),?_⟩,?_⟩
  · intro i r e v hv
    rcases e.1 with a|⟨b,u|⟨k,t⟩⟩
    · have h : v = 0 := e.2 (point 0) (.inl rfl)
        (fun w hw => (show w = 0 from hw).symm ▸ a) v hv
      exact h ▸ Nat.zero_le _
    · have h : pair 1 2 v := e.2 _ exactPair.1 (by
        rintro w (hw|hw)
        · exact (show w = 1 from hw).symm ▸ b
        · exact (show w = 2 from hw).symm ▸ u) v hv
      unfold pair either point at h
      unfold history
      omega
    · have h := e.2 (fun w => w = 1 ∨ k+3 ≤ w)
        (.inr ⟨.inl rfl,.inr ⟨k+3,fun _ h => .inr h⟩⟩)
        (fun w h => h.elim (fun z => z.symm ▸ b) (fun z => t w (by omega)))
        (k+2) (t _ (by omega))
      omega
  · rintro _ r (a|⟨_,u|⟨k,t⟩⟩)
    · exact ⟨0,a,by unfold law; decide⟩
    · exact ⟨2,u,by unfold law; decide⟩
    · exact ⟨k+3,t _ (by omega),by unfold law; omega⟩
  · intro series
    have h := ((fringe.baker_iff.mp series) (point 0)).mpr rfl
    have wrong : 1 = 0 := h.2 _ _ exactPair 1 (.inl rfl)
    contradiction

theorem local_loss :
    let q := both law history
    (∀ p, fringe.Revised p → fringe.Original p) ∧
    Determines law history q ∧ ¬DeterminismAt 0 law history ∧
    fringe.Original (implies history q) ∧ ¬fringe.Original q ∧
    ¬ Mixed fringe.Revised fringe.Original ∧ ¬fringe.Covered := by
  have d : Determines law history (both law history) := fun _ h => h
  have loss : ¬fringe.Original (both law history) := by
    rintro ⟨_,t⟩
    obtain ⟨v,h,l,hist⟩ := t () (fun v => v = 1 ∨ 3 ≤ v)
      (.inr ⟨.inl rfl,.inr ⟨3,fun _ h => .inr h⟩⟩)
    unfold law at l
    unfold history at hist
    omega
  have rule : ¬Mixed fringe.Revised fringe.Original :=
    fun m => loss (argument fringe.revised_alpha m _ _ _ d (.inl
      ⟨branch.2.2.1,branch.2.1⟩))
  refine ⟨fringe.bridge_iff_core.mpr ⟨.inl rfl,?_⟩,d,?_,
    first_transfer fringe.original_closure _ _ _ d branch.2.2.1,loss,rule,
    fun c => rule (finite_repair _ c)⟩
  · rintro _ _ (a|⟨h,_⟩)
    · exact ⟨0,a,.inl rfl⟩
    · exact ⟨1,h,.inr ⟨(),_,branch.1,.inl rfl⟩⟩
  · intro det
    have eq := (determinism_iff_unique _ _ _).mp det 2 (by unfold law; decide) (Nat.le_refl _)
    contradiction

def trimmed := fork (0 : Nat) 1 2

theorem regained :
    let q := both law history
    trimmed.Revised history ∧ trimmed.Original law ∧ ¬trimmed.Revised law ∧
    Mixed trimmed.Revised trimmed.Original ∧
    trimmed.Original q ∧ ¬trimmed.Revised q := by
  have e : trimmed.Exact () (pair 1 2) := fork_exact_pair (by decide) (by decide)
  have c : trimmed.Covered := by
    rintro i r (a | ⟨b,u⟩)
    · exact ⟨_,trimmed.exact_actual i,fun v h => (show v = 0 from h).symm ▸ a⟩
    · refine ⟨_,e,?_⟩
      rintro w (hw|hw)
      · exact (show w = 1 from hw).symm ▸ b
      · exact (show w = 2 from hw).symm ▸ u
  have hr : trimmed.Revised history :=
    (fork_revised (by decide : (0:Nat) ≠ 1) (by decide : (0:Nat) ≠ 2) history).mpr
      ⟨Nat.zero_le _,by unfold history; decide,Nat.le_refl _⟩
  have l : trimmed.Original law := (fork_original _ _ _ _).mpr
    ⟨by unfold law; decide, .inr (by unfold law; decide)⟩
  have mix := finite_repair _ c
  exact ⟨hr,l,fun h => (h.2 _ _ e 1 (.inl rfl)) rfl,mix,
    argument trimmed.revised_alpha mix law history _ (fun _ h => h) (.inl ⟨l,hr⟩),
    fun h => (h.2 _ _ e 1 (.inl rfl)).1 rfl⟩

theorem full_witness :
    let g := fork (0 : Nat) 0 0
    let h : Region Nat := fun v => v ≤ 1
    DeterminismAt 0 h law ∧ g.Revised h ∧ g.Original law ∧
    (∀ p, p 0 → g.Original p ∧ g.Revised p) := by
  let g := fork (0 : Nat) 0 0
  have ok : ∀ p : Region Nat, p 0 → g.Original p ∧ g.Revised p := by
    intro p a
    refine ⟨(fork_original _ _ _ _).mpr ⟨a,.inl a⟩,a,?_⟩
    intro i r e v hv
    have at0 : r 0 := e.1.elim id And.left
    have eq : v = 0 := e.2 _ (g.exact_actual i).1
      (fun w hw => (show w = 0 from hw).symm ▸ at0) v hv
    exact eq.symm ▸ a
  refine ⟨(determinism_iff_unique _ _ _).mpr ?_,(ok (fun v => v ≤ 1) (Nat.zero_le _)).2,
    (ok _ (by unfold law; decide)).1,ok⟩
  intro v h l
  unfold law at l
  omega

end Exchange

end Philosophy.Arguments.ConsequenceArgument
end
