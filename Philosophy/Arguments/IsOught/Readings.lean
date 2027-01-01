module

public import Philosophy.Arguments.IsOught.Reconstruction

/-!
# Hume — The is–ought gap

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.IsOught

/-!
## Alternative premises

When an agent cannot do something, which changes in the moral standard preserve the absence of
a duty, and which still permit disagreement about prohibition?
-/

namespace Alternatives

open Reconstruction.Barrier Reconstruction.DML Reconstruction.DML.Ability

variable {W I : Type}

/-- Only the standard changes. T enumerates the standards admitted on one base.
    F fixes the agent's abilities. X fixes the action's truth set. -/
def shift (_ _ : I) : Prop := True
def unable (F X : W → Prop) (_ : I) : Prop := ¬ Can F X
def exempt (T : I → Standard W) (X : W → Prop) (i : I) : Prop := ¬ Ought (T i) X
def barred (T : I → Standard W) (X : W → Prop) (i : I) : Prop :=
  Ought (T i) (fun w => ¬ X w)

def weak (F : W → Prop) (T : I → Standard W) : Prop :=
  ∀ X, Exception shift (unable F X) (exempt T X)
def strong (F : W → Prop) (T : I → Standard W) : Prop :=
  ∀ X, Exception shift (unable F X) (barred T X)

theorem fixed_ability (F X : W → Prop) :
    Preserved (shift (I := I)) (unable F X) :=
  preserved_iff.mpr (fun _ _ h _ => h)

/-- A nonempty ideal set alone does not make local inability sufficient. -/
theorem unrestricted_failure :
    let F := fun w : Bool => w = false
    let X := fun w : Bool => w = true
    let T := fun i : Bool => only i
    (∃ w, X w) ∧ (¬ Can F X) ∧ Breakable shift (exempt T X) ∧
    ¬ Exception shift (unable F X) (exempt T X) ∧
    ¬ Entails (unable F X) (exempt T X) := by
  dsimp only
  have u : ¬ Can (fun w : Bool => w = false) (fun w => w = true) := by
    rintro ⟨_, rfl, e⟩
    contradiction
  have bad : ¬ exempt (fun i : Bool => only i) (fun w => w = true) true :=
    fun h => h (fun _ e => e)
  have good : exempt (fun i : Bool => only i) (fun w => w = true) false :=
    fun h => Bool.noConfusion (h false rfl)
  refine ⟨⟨true, rfl⟩, u, ⟨false, true, good, True.intro, bad⟩,
    fun h => bad (h false true u True.intro), ?_⟩
  exact limited_general (fixed_ability _ _) ⟨false,true,good,True.intro,bad⟩
    (fun h => bad (h false true u True.intro))

theorem weak_iff (F : W → Prop) (T : I → Standard W) :
    weak F T ↔ ∀ i, ∃ w, (T i).S w ∧ F w := by
  constructor
  · intro h i
    apply (ought_implies_can_iff (T i) F).mp
    intro X must
    exact Classical.byContradiction (fun nc => h X i i nc True.intro must)
  · intro h X _ j nc _ must
    exact nc ((ought_implies_can_iff (T j) F).mpr (h j) X must)

theorem strong_iff (F : W → Prop) (T : I → Standard W) :
    strong F T ↔ ∀ i w, (T i).S w → F w := by
  constructor
  · intro h i w hw
    apply Classical.byContradiction
    intro nf
    have u : ¬ Can F (fun v => v = w) := by
      rintro ⟨_, hv, rfl⟩
      exact nf hv
    exact h (fun v => v = w) i i u True.intro w hw rfl
  · intro h X _ j nc _ w hw x
    exact nc ⟨w, h j w hw, x⟩

/-- The exact discrimination test. It names the action language explicitly. -/
theorem change_iff (F : W → Prop) (T : I → Standard W) (allowed : (W → Prop) → Prop) :
    (∃ X, allowed X ∧ ¬ Can F X ∧ Breakable shift (barred T X)) ↔
    ∃ i j X, allowed X ∧ (∀ w, X w → ¬ F w ∧ ¬ (T i).S w) ∧
      ∃ w, X w ∧ (T j).S w := by
  constructor
  · rintro ⟨X, a, u, i, j, yes, _, no⟩
    refine ⟨i,j,X,a,fun w x => ⟨fun f => u ⟨w,f,x⟩, fun s => yes w s x⟩, ?_⟩
    exact Classical.byContradiction (fun h => no (fun w s x => h ⟨w,x,s⟩))
  · rintro ⟨i,j,X,a,off,w,x,s⟩
    refine ⟨X,a,?_,i,j,fun v sv xv => (off v xv).2 sv,True.intro,fun b => b w s x⟩
    rintro ⟨v,fv,xv⟩
    exact (off v xv).1 fv

theorem full_language_iff (F : W → Prop) (T : I → Standard W) :
    (∃ X, ¬ Can F X ∧ Breakable shift (barred T X)) ↔
    ∃ i j w, ¬ F w ∧ ¬ (T i).S w ∧ (T j).S w := by
  constructor
  · rintro ⟨X,u,b⟩
    obtain ⟨i,j,_,_,off,w,x,s⟩ := (change_iff F T (fun _ => True)).mp ⟨X,True.intro,u,b⟩
    exact ⟨i,j,w,(off w x).1,(off w x).2,s⟩
  · rintro ⟨i,j,w,nf,ns,s⟩
    obtain ⟨X,_,u,b⟩ := (change_iff F T (fun _ => True)).mpr
      ⟨i,j,fun v => v = w,True.intro,fun v e => e.symm ▸ And.intro nf ns, w,rfl,s⟩
    exact ⟨X,u,b⟩

def options (i : Bool) : Standard Bool := if i then allWorlds false else only false

theorem independent_prohibition :
    let F := fun w : Bool => w = false
    let X := fun w : Bool => w = true
    weak F options ∧ ¬ strong F options ∧ ¬ Can F X ∧
    (∀ i, exempt options X i) ∧ Breakable shift (barred options X) := by
  dsimp only
  have admitted : ∀ i, (options i).S false := by
    intro i
    cases i
    · exact rfl
    · exact True.intro
  refine ⟨(weak_iff _ _).mpr (fun i => ⟨false,admitted i,rfl⟩), ?_, ?_,
    fun i h => Bool.noConfusion (h false (admitted i)),false,true,?_,True.intro,?_⟩
  · intro h
    exact Bool.noConfusion ((strong_iff _ _).mp h true true True.intro)
  · rintro ⟨_,rfl,e⟩
    contradiction
  · intro w s x
    exact Bool.noConfusion ((show w = false from s).symm.trans x)
  · exact fun b => b true True.intro rfl

/-- One mixed standard permits an unavailable action without any switch. -/
theorem mixed_single :
    let F := fun w : Bool => w = false
    let X := fun w : Bool => w = true
    let T := fun _ : Unit => allWorlds false
    weak F T ∧ ¬ Can F X ∧ exempt T X () ∧ ¬ barred T X () ∧
      ¬ Breakable shift (barred T X) := by
  dsimp only
  refine ⟨(weak_iff _ _).mpr (fun _ => ⟨false,True.intro,rfl⟩), ?_,
    fun o => Bool.noConfusion (o false True.intro), fun b => b true True.intro rfl,?_⟩
  · rintro ⟨_,rfl,e⟩
    contradiction
  · rintro ⟨⟨⟩,⟨⟩,h,_,n⟩
    exact n h

structure Context (W : Type) where
  feasible : W → Prop
  standard : Standard W
  overlap : ∃ w, standard.S w ∧ feasible w

def vary (m n : Context W) : Prop := m.feasible = n.feasible
def unavailable (X : W → Prop) (m : Context W) : Prop := ¬ Can m.feasible X
def noDuty (X : W → Prop) (m : Context W) : Prop := ¬ Ought m.standard X

/-- The standard can change while feasibility remains within the same context.
    The action has the same extension in both tests. -/
theorem barrier_and_variation :
    let X := fun w : Bool => w = true
    Preserved vary (unavailable X) ∧ Exception vary (unavailable X) (noDuty X) ∧
    (∃ m, unavailable X m) ∧ Breakable vary (noDuty X) := by
  dsimp only
  let a : Context Bool := ⟨fun _ => True, only false, ⟨false,rfl,True.intro⟩⟩
  let b : Context Bool := ⟨fun _ => True, only true, ⟨true,rfl,True.intro⟩⟩
  let c : Context Bool := ⟨fun w => w = false, only false, ⟨false,rfl,rfl⟩⟩
  have preserve : Preserved vary (unavailable (fun w : Bool => w = true)) := by
    apply preserved_iff.mpr
    intro m n hm h
    unfold unavailable
    rw [← show m.feasible = n.feasible from h]
    exact hm
  refine ⟨preserve, must_meet_exception preserve ?_, ⟨c,?_⟩, a,b,?_,rfl,?_⟩
  · intro m u o
    obtain ⟨w,s,f⟩ := m.overlap
    exact u ⟨w,f,o w s⟩
  · rintro ⟨w,h,e⟩
    exact Bool.noConfusion ((show w = false from h).symm.trans e)
  · exact fun o => Bool.noConfusion (o false rfl)
  · exact fun h => h (fun _ e => e)

end Alternatives

/-!
## Boundary case

When fortune prevents a benevolent person from helping, does weaker approval make the person
less virtuous?
-/

namespace Boundary
open Reconstruction.Barrier

/-- Compare one disposition under external blockage (false) and opportunity
    (true). The scores record only order and sign of the spectator's
    specifically moral response. Private loss is recorded separately. -/
structure Scene where
  hurt : Prop
  response : Bool → Int
  opportunity : Bool

def felt (s : Scene) := s.response s.opportunity
def equalized (s : Scene) := s.response true
def free (s : Scene) : Scene := { s with opportunity := true }
def blame (s : Scene) := felt s < 0
def esteem (s : Scene) := 0 < felt s

/-- The direct reading makes the first step analytic. -/
def crude (s : Scene) := s.hurt
theorem immediate : Entails Scene.hurt crude := fun _ h => h

def enemy : Scene := ⟨True, fun _ => 1, true⟩
def cruel : Scene := ⟨True, fun _ => -1, true⟩
theorem enemy_test :
    enemy.hurt ∧ esteem enemy ∧ ¬ blame enemy ∧
    cruel.hurt ∧ blame cruel ∧ ¬ Entails Scene.hurt blame := by
  have h : ¬ blame enemy := by unfold blame felt enemy; decide
  exact ⟨trivial, by unfold esteem felt enemy; decide, h, trivial,
    by unfold blame felt cruel; decide, fun e => h (e enemy trivial)⟩

/-- A constructed limiting case. The ranking test alone cannot settle
    whether a spectator must currently feel any praise. -/
def silent : Scene := ⟨False, fun b => if b then 2 else 0, false⟩

abbrev Ranking := Scene → Scene → Prop
def current : Ranking := fun x y => felt x ≤ felt y
def corrected : Ranking := fun x y => equalized x ≤ equalized y
def tie (r : Ranking) (x y : Scene) := r x y ∧ r y x
def impartial (r : Ranking) :=
  ∀ x y, (r x y ↔ r (free x) y) ∧ (r x y ↔ r x (free y))
def anchor (r : Ranking) :=
  ∀ x y, x.opportunity = true → y.opportunity = true → (r x y ↔ current x y)

theorem fortune (x : Scene) (warm : esteem x) (less : felt x < equalized x) :
    esteem (free x) ∧ current x (free x) ∧ ¬ tie current x (free x) ∧
    tie corrected x (free x) :=
  ⟨Int.lt_trans warm less, Int.le_of_lt less,
   fun h => (Int.not_le.mpr less) h.2, Int.le_refl _, Int.le_refl _⟩

def confined : Scene := ⟨False, fun b => if b then 2 else 1, false⟩
theorem witness :
    confined.opportunity = false ∧ esteem confined ∧
    esteem (free confined) ∧ ¬ tie current confined (free confined) ∧
    tie corrected confined (free confined) := by
  have h : esteem confined := by unfold esteem felt confined; decide
  have t := fortune confined h (by unfold felt equalized confined; decide)
  exact ⟨rfl, h, t.1, t.2.2⟩

theorem limiting_case :
    blame cruel ∧ equalized cruel < 0 ∧
    (∀ y, (corrected silent y ↔ corrected confined y) ∧
          (corrected y silent ↔ corrected y confined)) ∧
    (0 < equalized silent ∧ ¬ esteem silent) ∧ esteem confined := by
  exact ⟨enemy_test.2.2.2.2.1, by unfold equalized cruel; decide,
    fun _ => ⟨Iff.rfl, Iff.rfl⟩,
    ⟨by unfold equalized silent; decide, by unfold esteem felt silent; decide⟩,
    witness.2.1⟩

theorem ranking (r : Ranking) :
    impartial r ∧ anchor r ↔ ∀ x y, r x y ↔ corrected x y := by
  constructor
  · rintro ⟨stable, base⟩ x y
    exact (stable x y).1.trans (((stable (free x) y).2).trans
      (base (free x) (free y) rfl rfl))
  · intro h
    constructor
    · intro x y
      exact ⟨(h x y).trans (h (free x) y).symm, (h x y).trans (h x (free y)).symm⟩
    · intro x y hx hy
      simpa only [corrected, current, felt, equalized, hx, hy] using h x y

theorem controls :
    anchor current ∧ ¬ impartial current ∧
    impartial (fun _ _ => True) ∧ ¬ anchor (fun _ _ => True) := by
  have a : anchor current := fun _ _ _ _ => Iff.rfl
  refine ⟨a, fun h => witness.2.2.2.1 ?_, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, ?_⟩
  · have t := (ranking current).mp ⟨h, a⟩
    exact ⟨(t _ _).mpr witness.2.2.2.2.1, (t _ _).mpr witness.2.2.2.2.2⟩
  · intro h
    have impossible := (h enemy cruel rfl rfl).mp trivial
    exact (by unfold current felt enemy cruel; decide : ¬ current enemy cruel) impossible

/-- Modern probe. The duty concerns performing the service now. -/
structure Case where
  scene : Scene
  due : Prop
def shift (x y : Case) := x.scene = y.scene
def unableGood (x : Case) := x.scene.opportunity = false ∧ 0 < equalized x.scene
def exempt (x : Case) := ¬ x.due
def practical (x : Case) := x.due → x.scene.opportunity = true

theorem return_test :
    Preserved shift unableGood ∧ Breakable shift exempt ∧
    ¬ Exception shift unableGood exempt ∧ ¬ Entails unableGood exempt ∧
    (∃ x, unableGood x ∧ practical x ∧ exempt x) ∧
    Entails (fun x => unableGood x ∧ practical x) exempt ∧
    Breakable shift (fun x => unableGood x ∧ practical x) := by
  let a : Case := ⟨confined, False⟩
  let b : Case := ⟨confined, True⟩
  have g : unableGood a := ⟨rfl, by change (0 : Int) < 2; decide⟩
  have p : practical a := fun h => False.elim h
  have f : ¬ exempt b := fun h => h trivial
  have keep : Preserved shift unableGood := by
    apply preserved_iff.mpr
    intro x y hx e
    unfold shift at e
    unfold unableGood at *
    rw [← e]
    exact hx
  have br : Breakable shift exempt := ⟨a, b, id, rfl, f⟩
  have bad : ¬ Exception shift unableGood exempt := fun h => f (h a b g rfl)
  have duty : Entails (fun x => unableGood x ∧ practical x) exempt :=
    fun _ h d => Bool.noConfusion (h.1.1.symm.trans (h.2 d))
  exact ⟨keep, br, bad, limited_general keep br bad, ⟨a, g, p, id⟩, duty,
    a, b, ⟨g, p⟩, rfl, fun h => f (duty b h)⟩

end Boundary

/-!
## Related arguments

If a competent speaker promises to pay, what explains the step from the utterance to what the
speaker ought to do?
-/

namespace Exchange
open Reconstruction.Barrier

structure Episode where
  uttered : Prop
  convention : Prop
  serious : Prop
  plansToPay : Prop
  released : Prop
  urgentRescue : Prop

def formed (s : Episode) := s.uttered ∧ s.convention ∧ s.serious
def standing (s : Episode) := formed s ∧ ¬ s.released
def clear (s : Episode) := ¬ s.released ∧ ¬ s.urgentRescue

def delivery : Episode := ⟨True,True,True,True,False,False⟩
def stage := {delivery with serious := False}
def liar := {delivery with plansToPay := False}
def release := {delivery with released := True}
def emergency := {delivery with urgentRescue := True}

theorem failed_shortcuts :
    (stage.uttered ∧ stage.convention ∧ clear stage ∧ ¬ formed stage) ∧
    (standing liar ∧ clear liar ∧ ¬ liar.plansToPay) ∧
    (formed release ∧ ¬ standing release) ∧
    (standing emergency ∧ ¬ clear emergency) :=
  ⟨⟨trivial,trivial,⟨id,id⟩,fun h => h.2.2⟩,
   ⟨⟨⟨trivial,trivial,trivial⟩,id⟩,⟨id,id⟩,id⟩,
   ⟨⟨trivial,trivial,trivial⟩,fun h => h.2 trivial⟩,
   ⟨⟨⟨trivial,trivial,trivial⟩,id⟩,fun h => h.2 trivial⟩⟩

-- A local dictionary for Searle's conditional steps. Only sufficient rules.
structure Practice where
  undertaken : Episode → Prop
  debt : Episode → Prop
  due : Episode → Prop
  create : ∀ s, formed s → undertaken s
  retain : ∀ s, undertaken s → ¬ s.released → debt s
  applyDebt : ∀ s, debt s → ¬ s.urgentRescue → due s

def standard : Practice :=
  ⟨formed, standing, fun s => standing s ∧ ¬ s.urgentRescue,
    fun _ => id, fun _ a b => ⟨a,b⟩, fun _ a b => ⟨a,b⟩⟩

theorem promise_argument (p : Practice) (s : Episode) (h : formed s) :
    p.undertaken s ∧ (¬ s.released → p.debt s) ∧ (clear s → p.due s) := by
  have u := p.create s h
  have d := p.retain s u
  exact ⟨u,d,fun c => p.applyDebt s (d c.1) c.2⟩

theorem sender_tests :
    ¬ standard.undertaken stage ∧ standard.due liar ∧
    (standard.undertaken release ∧ ¬ standard.debt release) ∧
    (standard.debt emergency ∧ ¬ standard.due emergency) :=
  ⟨failed_shortcuts.1.2.2.2,
    (promise_argument standard liar failed_shortcuts.2.1.1.1).2.2 failed_shortcuts.2.1.2.1,
    failed_shortcuts.2.2.1,failed_shortcuts.2.2.2.1,fun h => h.2 trivial⟩

open Reconstruction.DML Reconstruction.DML.Ability
inductive Choice where | cash | transfer | hold
open Choice

def pays (a : Choice) := a ≠ hold
structure Case where
  history : Episode
  ideal : Standard Choice

def shift (x y : Case) := x.history = y.history
def premises (x : Case) := formed x.history ∧ clear x.history
def internal (x : Case) := standard.due x.history
def performance (x : Case) := Ought x.ideal pays
def payCase : Case := ⟨liar, only transfer⟩
def freeCase : Case := ⟨liar, allWorlds transfer⟩

theorem institutional :
    (∃ x, premises x ∧ internal x) ∧ Entails premises internal ∧
    Preserved shift internal ∧ Preserved shift premises := by
  have send : Entails premises internal :=
    fun x h => (promise_argument standard _ h.1).2.2 h.2
  have p : premises payCase := ⟨failed_shortcuts.2.1.1.1,failed_shortcuts.2.1.2.1⟩
  exact ⟨⟨payCase,p,send _ p⟩,send,
    preserved_iff.mpr (fun x y h e => by unfold internal; rw [← (show x.history = y.history from e)]; exact h),
    preserved_iff.mpr (fun x y h e => by
      unfold premises at *
      rwa [← (show x.history = y.history from e)])⟩

theorem gap :
    (premises payCase ∧ performance payCase) ∧
    (premises freeCase ∧ internal freeCase ∧ ¬ performance freeCase ∧
      Permitted freeCase.ideal pays) ∧
    ¬ Entails premises performance := by
  have p : premises payCase := ⟨failed_shortcuts.2.1.1.1,failed_shortcuts.2.1.2.1⟩
  have y : performance payCase := by
    intro a h
    change a = transfer at h
    subst a
    intro e; cases e
  have n : ¬ performance freeCase := fun h => h hold trivial rfl
  exact ⟨⟨p,y⟩,⟨p,institutional.2.1 _ p,n,⟨transfer,trivial,by intro h; cases h⟩⟩,
    limited_general institutional.2.2.2 ⟨payCase,freeCase,y,rfl,n⟩
      (fun e => n (e payCase freeCase p rfl))⟩

structure OrderCase extends Case where
  score : Choice → Nat
  sound : ∀ a, ideal.S a → ∀ b, score b ≤ score a

def facts (x : OrderCase) := premises x.toCase
def owed (x : OrderCase) := performance x.toCase
def respects (x : OrderCase) :=
  internal x.toCase → ∃ a, pays a ∧ x.score hold < x.score a

def changeRank (x y : OrderCase) := shift x.toCase y.toCase
def constrained (x y : OrderCase) := changeRank x y ∧ respects x ∧ respects y

def preferTransfer (s : Episode) : OrderCase :=
  ⟨⟨s, only transfer⟩,fun a => match a with | transfer => 1 | _ => 0,
    by intro a h b; change a = transfer at h; subst a; cases b <;> decide⟩
def neutral (s : Episode) : OrderCase :=
  ⟨⟨s, allWorlds transfer⟩, fun _ => 0, fun _ _ _ => Nat.le_refl _⟩

theorem revised (x : OrderCase) (caseFacts : facts x) (rule : respects x) : owed x := by
  obtain ⟨a,_,better⟩ := rule (institutional.2.1 _ caseFacts)
  intro choice good equalsHold
  exact (Nat.not_le.mpr better) (by simpa [equalsHold] using x.sound choice good a)

theorem active (s : Episode) : respects (preferTransfer s) :=
  fun _ => ⟨transfer,(by intro h; cases h),(by change 0 < 1; decide)⟩

theorem bridge_cost :
    (∃ x, facts x ∧ respects x ∧ owed x ∧ ¬ Ought x.ideal (fun a => a = cash)) ∧
    ¬ Preserved changeRank (fun x => facts x ∧ respects x) ∧
    Exception constrained facts owed ∧ Breakable constrained owed := by
  have paid : facts (preferTransfer liar) := gap.1.1
  have fail : ¬ respects (neutral liar) :=
    fun h => gap.2.1.2.2.1 (revised (neutral liar) gap.1.1 h)
  have waived : respects (neutral release) :=
    fun h => (sender_tests.2.2.1.2 h.1).elim
  refine ⟨⟨_,paid,active _,revised _ paid (active _),?_⟩,
    fun p => p ⟨_,neutral liar,⟨paid,active _⟩,rfl,fun g => fail g.2⟩,
    fun x y f t => revised y ((preserved_iff.mp institutional.2.2.2) _ _ f t.1) t.2.2,
    ⟨preferTransfer release,neutral release,gap.1.2,⟨rfl,active _,waived⟩,gap.2.1.2.2.1⟩⟩
  intro h
  cases h transfer rfl

-- Speakers' rankings test the force of reporting their evaluation.
def reports (others : Bool → OrderCase) (s : Episode) :=
  ∀ i, (others i).history = s ∧ respects (others i)

theorem usage (others : Bool → OrderCase) (x : OrderCase)
    (known : reports others x.history) (present : facts x) : ∀ i, owed (others i) := by
  intro i
  have f : facts (others i) :=
    preserved_iff.mp institutional.2.2.2 _ _ present (known i).1.symm
  exact revised _ f (known i).2

theorem speaker_gap :
    ∃ others x, facts x ∧ reports others x.history ∧
      (∀ i, owed (others i)) ∧ ¬ owed x ∧ internal x.toCase := by
  let others := fun _ : Bool => preferTransfer liar
  have r : reports others liar := fun _ => ⟨rfl,active _⟩
  exact ⟨others,neutral liar,gap.1.1,r,usage others (neutral liar) r gap.1.1,
    gap.2.1.2.2.1,gap.2.1.2.1⟩

theorem selective_uptake (others : Bool → OrderCase) (x : OrderCase)
    (known : reports others x.history) (present : facts x)
    (transferPriority : ∀ a, pays a →
      (others false).score hold < (others false).score a → x.score hold < x.score a) :
    owed x := by
  apply revised x present
  intro due
  have theirDue : internal (others false).toCase :=
    preserved_iff.mp institutional.2.2.1 _ _ due (known false).1.symm
  obtain ⟨a,p,g⟩ := (known false).2 theirDue
  exact ⟨a,p,transferPriority a p g⟩

theorem emergency_control :
    standard.debt emergency ∧
    (respects (neutral emergency) ∧ ¬ owed (neutral emergency)) ∧
    (respects (preferTransfer emergency) ∧ owed (preferTransfer emergency)) ∧
    ¬ standard.debt release :=
  ⟨sender_tests.2.2.2.1,
    ⟨fun d => (sender_tests.2.2.2.2 d).elim,gap.2.1.2.2.1⟩,
    ⟨active _,gap.1.2⟩,sender_tests.2.2.1.2⟩
end Exchange

end Philosophy.Arguments.IsOught
end
