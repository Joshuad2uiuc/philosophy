module

public import Philosophy.Arguments.IntellectualistRegress.Reconstruction

/-!
# Ryle — The intellectualist regress

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.IntellectualistRegress

/-!
## Alternative premises

Can two agents who respond correctly to both signs still differ in use of an instruction?
-/

namespace Alternatives
open Reconstruction Direction Operation Presentation
abbrev Policy := Maxim → Direction → Direction
def active : Policy := fun m d => m d
def copy : Policy := fun _ d => d
def flipped : Maxim
  | push => pull
  | pull => push
def ordinary (p : Policy) := ∀ d, p rule d = d
def alternate (p : Policy) := ∀ d, p flipped d = flipped d
def follows (p : Policy) := ∀ m d, p m d = m d
def localUse (p : Policy) := ∀ m n d, m d = n d → p m d = p n d

theorem separation : ordinary active ∧ ordinary copy ∧ alternate active ∧
    ¬ alternate copy ∧ (∀ d, response practical d = copy rule d) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl, (fun h => by cases h push),fun _ => rfl⟩

-- This policy silently substitutes the standard instruction whenever
-- the two signs prescribe a common movement.
def shortcut : Policy := fun m d => if m push = m pull then d else m d

theorem transfer_failure : ordinary shortcut ∧ alternate shortcut ∧ ¬ follows shortcut := by
  refine ⟨fun d => ?_, fun d => ?_,fun h => ?_⟩
  · simp [shortcut,rule]
  · simp [shortcut,flipped]
  · have e := h (fun _ => pull) push
    simp [shortcut] at e

theorem criterion (p : Policy) : follows p ↔ ordinary p ∧ alternate p ∧ localUse p := by
  constructor
  · intro h
    exact ⟨h rule,h flipped,fun m n d eq => (h m d).trans (eq.trans (h n d).symm)⟩
  · rintro ⟨std, alt, loc⟩ m d
    by_cases same : m d = d
    · exact (loc m rule d same).trans ((std d).trans same.symm)
    · have e : m d = flipped d := by
        cases d <;> cases h : m _ <;> simp_all [flipped]
      exact (loc m flipped d e).trans ((alt d).trans e.symm)

-- Use the original practice at the ordinary input. Vary rule use,
-- keeping response-based intelligence and lack of reflection fixed.
def exercise (p : Policy) : Practice Operation Maxim :=
  { door practical false with
    intelligent := fun a => a = opening ∧ ordinary p
    uses := fun m a => a = opening ∧ m = rule ∧ follows p }

theorem automatic : (exercise active).Intellectual ∧ ¬ (exercise copy).Intellectual ∧
    ¬ (exercise active).Legend ∧ ¬ (exercise active).Explicit := by
  have live : (exercise active).intelligent opening := ⟨rfl,separation.1⟩
  have no := (exercise active).regress live (door_well_founded.apply opening)
  refine ⟨?_, ?_, no, ?_⟩
  · rintro _ ⟨rfl,_⟩
    exact ⟨rule,rfl,⟨rfl,fun _ => rfl⟩,rfl,rfl,fun _ _ => rfl⟩
  · intro h
    obtain ⟨_,_,_,_,_,tracking⟩ := h opening ⟨rfl,separation.2.1⟩
    exact separation.2.2.2.1 (tracking flipped)
  · intro h
    obtain ⟨_,_,c,_⟩ := h opening live rule
      ⟨rfl,⟨rfl,fun _ => rfl⟩,rfl,rfl,fun _ _ => rfl⟩
    cases c.1

end Alternatives

/-!
## Boundary case

Does Ryle’s regress return if planning is required only when rules compete?
-/

namespace Boundary
open Reconstruction
variable {A P : Type}

def demand (s : Practice A P) (applies : A → Prop) :=
  ∀ a, applies a → s.intelligent a → ∃ r, s.Guide r a

theorem boundary (s : Practice A P) (scope : A → Prop) (a : A)
    (inside : scope a) (ia : s.intelligent a) (stop : Acc s.before a)
    (rule : demand s scope) :
    ∃ x r, scope x ∧ s.intelligent x ∧ s.Guide r x ∧ ¬scope r := by
  induction stop with
  | intro a _ ih =>
    obtain ⟨r,h⟩ := rule a inside ia
    by_cases active : scope r
    · exact ih r (s.earlier h) active h.1
    · exact ⟨a,r,inside,ia,h,active⟩

theorem closed (s : Practice A P) (scope : A → Prop) (a : A)
    (inside : scope a) (ia : s.intelligent a) (stop : Acc s.before a)
    (again : ∀ x r, scope x → s.Guide r x → scope r) : ¬demand s scope := by
  intro h
  obtain ⟨x,r,hx,_,g,no⟩ := boundary s scope a inside ia stop h
  exact no (again x r hx g)

inductive Act | choose | rescue
inductive Rule | relevance | swim | recipe
open Act Rule

def swimmer : Practice Act Rule where
  before r a := r = choose ∧ a = rescue
  intelligent _ := True
  knows _ := True
  apt p a := (p = swim ∧ a = rescue) ∨ (p = relevance ∧ a = choose)
  uses p a := (p = swim ∧ a = rescue) ∨ (p = relevance ∧ a = choose)
  considers r p := r = choose ∧ p = swim
  steers r a := r = choose ∧ a = rescue

theorem limited :
    swimmer.Intellectual ∧ swimmer.Selection ∧
    demand swimmer (fun a => a = rescue) ∧
    swimmer.knows recipe ∧ ¬swimmer.apt recipe rescue ∧
    swimmer.Applied relevance choose ∧
    ¬swimmer.Explicit ∧ ¬swimmer.Legend := by
  have bottom : Acc swimmer.before choose := .intro _ (fun _ h => by cases h.2)
  have k : swimmer.Intellectual := by
    intro a _
    cases a
    · exact ⟨relevance,trivial,.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩
    · exact ⟨swim,trivial,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
  have c : swimmer.Selection := fun _ _ _ _ _ _ => trivial
  have no := swimmer.regress (a := choose) trivial bottom
  refine ⟨k,c,?_,trivial,by simp [swimmer],⟨trivial,.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩,
    fun ex => no (swimmer.bridges k ex c),no⟩
  rintro _ rfl _
  exact ⟨choose,trivial,swim,⟨trivial,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

-- The candidate list is larger than the set of apt maxims.
def candidates (a : Act) (p : Rule) :=
  swimmer.apt p a ∨ (a = rescue ∧ p = recipe)

def alternatives (a : Act) :=
  ∃ p q, candidates a p ∧ candidates a q ∧ p ≠ q

theorem compete :
    (∀ a, alternatives a ↔ a = rescue) ∧ demand swimmer alternatives ∧
    (∃ r, swimmer.Guide r rescue ∧ swimmer.intelligent r ∧ ¬alternatives r) := by
  have test (a : Act) : alternatives a ↔ a = rescue := by
    constructor
    · rintro ⟨p,q,h,k,ne⟩
      cases a
      · simp [candidates,swimmer] at h k
        exact False.elim (ne (h.trans k.symm))
      · rfl
    · rintro rfl
      exact ⟨swim,recipe,.inl (.inl ⟨rfl,rfl⟩),.inr ⟨rfl,rfl⟩,by intro h; cases h⟩
  have choice := limited.2.2.1
  refine ⟨test,fun a h => choice a ((test _).mp h),?_⟩
  obtain ⟨r,hr⟩ := choice rescue rfl trivial
  exact ⟨r,hr,hr.1,fun p => by
    have h := swimmer.earlier hr
    have eq := (test _).mp p
    exact Act.noConfusion (h.1.symm.trans eq)⟩

structure Agent where
  pick : Bool → Rule
  perform : Rule → Bool → Bool

-- Two conditions require different implementations of the same instruction.
def succeeds (c : Agent) (b : Bool) (p : Rule) :=
  p = swim ∧ c.perform p b = b
def alone (c : Agent) (b : Bool) := succeeds c b (c.pick b)
def prompted (c : Agent) := ∀ b, succeeds c b swim
def correctChoice (c : Agent) := ∀ b, c.pick b = swim

theorem diagnose (c : Agent) :
    (∀ b, alone c b) ↔ correctChoice c ∧ prompted c := by
  constructor
  · intro all
    have h : correctChoice c := fun b => (all b).1
    exact ⟨h,fun b => h b ▸ (all b)⟩
  · rintro ⟨choice,act⟩ b
    unfold alone
    rw [choice b]
    exact act b

def distracted : Agent := ⟨fun b => if b then recipe else swim,fun _ b => b⟩
def rigid : Agent := ⟨fun _ => swim,fun _ _ => false⟩
def adaptable : Agent := ⟨fun _ => swim,fun _ b => b⟩

theorem prompt_test :
    alone distracted false ∧ alone rigid false ∧
    ¬alone distracted true ∧ ¬alone rigid true ∧
    prompted distracted ∧ ¬correctChoice distracted ∧
    ¬prompted rigid ∧ correctChoice rigid ∧
    (∀ b, alone adaptable b) := by
  simp [alone,distracted,rigid,adaptable,prompted,correctChoice,succeeds,Bool.forall_bool]

-- Even a single criterion of relevance has two competing applications.
def ways (a : Act) := a = choose ∧
  ∃ u v : Bool → Bool, u false = v false ∧ u true ≠ v true

theorem reopened :
    ways choose ∧ ¬demand swimmer (fun a => alternatives a ∨ ways a) := by
  have w : ways choose := ⟨rfl,id,fun _ => false,rfl,Ne.symm Bool.false_ne_true⟩
  have start : alternatives rescue := (compete.1 rescue).mpr rfl
  have stop : Acc swimmer.before rescue := by
    refine .intro _ ?_
    intro a eq
    have h := eq.1
    subst a
    exact .intro _ (fun _ impossible => by cases impossible.2)
  refine ⟨w,closed swimmer _ rescue (.inl start) trivial stop ?_⟩
  intro x r _ g
  have eq : r = choose := (swimmer.earlier g).1
  exact .inr (eq.symm ▸ w)

def competingActs (available : Agent → Prop) :=
  ∃ c d, available c ∧ available d ∧ correctChoice c ∧ correctChoice d ∧
    alone c false ∧ alone d false ∧ alone c true ∧ ¬alone d true

def strengthened (available : Agent → Prop) :=
  demand swimmer (fun a => alternatives a ∨ (a = choose ∧ competingActs available))

theorem conditional (available : Agent → Prop) :
    strengthened available ↔ ¬competingActs available := by
  constructor
  · intro req rivals
    obtain ⟨r,guide⟩ := req choose (.inr ⟨rfl,rivals⟩) trivial
    have h : choose = rescue := (swimmer.earlier guide).2
    cases h
  · intro sole a p
    exact compete.2.1 a (p.elim id (fun h => False.elim (sole h.2)))

theorem vary_methods :
    strengthened (fun c => c = adaptable) ∧
    ¬strengthened (fun c => c = adaptable ∨ c = rigid) ∧
    (∀ b, alone adaptable b) ∧ ¬swimmer.Legend := by
  rw [conditional,conditional]
  refine ⟨?_,?_,fun _ => ⟨rfl,rfl⟩,limited.2.2.2.2.2.2.2⟩
  · rintro ⟨c,d,rfl,rfl,_,_,_,_,yes,no⟩
    exact no yes
  · intro h
    exact h ⟨adaptable,rigid,.inl rfl,.inr rfl,fun _ => rfl,fun _ => rfl,
      ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun k => Bool.false_ne_true k.2⟩

structure Pipeline where
  message : Bool → Bool
  execute : Bool → Bool → Bool

def success (p : Pipeline) := ∀ b, p.execute (p.message b) b = b
def blind (p : Pipeline) := ∀ m, p.execute m false = p.execute m true
def fixed (p : Pipeline) := p.message false = p.message true
def clamp (p : Pipeline) (m : Bool) := ∀ b, p.execute m b = b

theorem shift (p : Pipeline) (h : success p) :
    (blind p → ¬fixed p) ∧ (fixed p → clamp p (p.message false)) := by
  constructor
  · intro b e
    exact Bool.false_ne_true ((h false).symm.trans
      ((b _).trans ((congrArg (fun m => p.execute m true) e).trans (h true))))
  · intro e b
    cases b
    · exact h false
    · rw [show p.message false = p.message true from e]
      exact h true

def general : Pipeline := ⟨fun _ => false,fun _ b => b⟩
def specific : Pipeline := ⟨id,fun m _ => m⟩

theorem intervention :
    success general ∧ success specific ∧ fixed general ∧ blind specific ∧
    clamp general false ∧ ¬∃ m, clamp specific m := by
  refine ⟨fun _ => rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,?_⟩
  rintro ⟨m,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

def responsive : Pipeline := ⟨fun _ => false,fun m b => m ^^ b⟩

theorem invert :
    fixed responsive ∧ success responsive ∧ clamp responsive false ∧
    (∀ b, responsive.execute true b ≠ b) ∧ (∀ m, clamp general m) ∧
    (∀ b, responsive.execute (responsive.message b) b =
      general.execute (general.message b) b) := by
  simp [fixed,success,clamp,responsive,general]

def diverted : Agent := ⟨distracted.pick,fun r b =>
  match r with
  | recipe => !b
  | _ => b⟩

def moves (a : Agent) (b : Bool) := a.perform (a.pick b) b = b

theorem movement :
    (∀ b, moves distracted b) ∧ moves diverted false ∧ moves rigid false ∧
    ¬moves diverted true ∧ ¬moves rigid true ∧
    (∀ b, diverted.perform swim b = b) ∧ rigid.perform swim true ≠ true ∧
    (∀ b, diverted.perform recipe b ≠ b) := by
  simp [moves,distracted,diverted,rigid]

end Boundary

/-!
## Related arguments

Can the operation linking knowledge with action be divided into further operations, and would
that force the regress of prior plans?
-/

namespace Exchange
open Reconstruction

variable {A P : Type}
def Via (s : Practice A P) (D : A → A → Prop) (r a : A) :=
  D r a ∧ s.intelligent r ∧ ∃ p, s.Applied p a ∧ s.considers r p ∧ s.steers r a
def Require (s : Practice A P) (D : A → A → Prop) :=
  ∀ a, s.intelligent a → ∃ r, Via s D r a

theorem anterior (s : Practice A P) : Require s s.before ↔ s.Legend := by
  constructor
  · intro h a ha
    obtain ⟨r,d,i,p,u,c,g⟩ := h a ha
    exact ⟨r,i,p,u,d,c,g⟩
  · intro h a ha
    obtain ⟨r,i,p,u,d,c,g⟩ := h a ha
    exact ⟨r,d,i,p,u,c,g⟩

theorem dependence (s : Practice A P) (D : A → A → Prop) {a : A}
    (i : s.intelligent a) (acc : Acc D a) : ¬ Require s D := by
  intro h
  apply Practice.regress {s with before := D} (a := a) i acc
  exact (anterior {s with before := D}).mp h

-- One occurrence of considering the maxim can steer both strokes.
def strokes : Practice Nat Unit where
  before := (· < ·)
  intelligent := fun _ => True
  knows := fun _ => True
  apt := fun _ _ => True
  uses := fun _ _ => True
  considers := fun r _ => r = 0
  steers := fun r _ => r = 0

theorem shared : strokes.Guide 0 1 ∧ strokes.Guide 0 2 ∧
    (∀ n, strokes.Guide 0 (n + 1)) ∧ (¬ ∃ r, strokes.Guide r 0) ∧
    ¬ strokes.Legend := by
  have later (n : Nat) : strokes.Guide 0 (n+1) :=
    ⟨trivial,(),⟨trivial,trivial,trivial⟩,Nat.zero_lt_succ n,rfl,rfl⟩
  exact ⟨later 0,later 1,later,fun ⟨r,h⟩ => Nat.not_lt_zero r (strokes.earlier h),
    strokes.regress (a := 0) trivial (Nat.lt_wfRel.wf.apply 0)⟩

theorem own_plan : Require strokes (· ≤ ·) ∧
    (∀ r, Via strokes (· ≤ ·) r 0 → r = 0) ∧ ¬ Require strokes strokes.before :=
  ⟨fun _ _ => ⟨0,Nat.zero_le _,trivial,(),⟨trivial,trivial,trivial⟩,rfl,rfl⟩,
    fun _ h => Nat.eq_zero_of_le_zero h.1,
    fun h => shared.2.2.2.2 ((anterior strokes).mp h)⟩

-- Two coincident acts can even require distinct guides.
def tandem : Practice Bool Unit where
  before := fun _ _ => False
  intelligent := fun _ => True
  knows := fun _ => True
  apt := fun _ _ => True
  uses := fun _ _ => True
  considers := fun _ _ => True
  steers := fun r a => r ≠ a

theorem coincident : Require tandem (· ≠ ·) ∧ ¬ tandem.Legend ∧
    ∀ (D : Bool → Bool → Prop), Require tandem D → ¬ Acc D true := by
  refine ⟨?_,tandem.regress (a := true) trivial (.intro _ fun _ h => h.elim),
    fun D h a => dependence tandem D trivial a h⟩
  intro b _
  have ne : (!b) ≠ b := by cases b <;> decide
  exact ⟨!b,ne,trivial,(),⟨trivial,trivial,trivial⟩,trivial,ne⟩

-- In the subdivision argument there need be no intelligent parts at all.
def Divide (mixed : A → Prop) (part : A → A → Prop) :=
  ∀ a, mixed a → ∃ b, part b a ∧ mixed b

theorem subdivision (mixed : A → Prop) (part : A → A → Prop) {a : A}
    (h : mixed a) (acc : Acc part a) : ¬ Divide mixed part := by
  intro recur
  induction acc with
  | intro x _ ih =>
    obtain ⟨y,hp,hy⟩ := recur x h
    exact ih y hp hy

theorem displaced : Divide (fun n : Nat => n > 0) (fun x y => y < x) ∧
    (∀ n, Acc strokes.before n) ∧ ¬ strokes.Legend :=
  ⟨fun n _ => ⟨n+1,Nat.lt_succ_self n,Nat.zero_lt_succ n⟩,
    Nat.lt_wfRel.wf.apply, shared.2.2.2.2⟩

-- A diver receives one of two instructions, follow or reverse the signal.
-- The first component encodes a rule. The motor receives code and signal.
structure Device where
  encode : Bool → Bool
  motor : Bool → Bool → Bool

def run (d : Device) (p signal : Bool) := d.motor (d.encode p) signal
def obey (d : Device) := ∀ p x, run d p x = (p ^^ x)
def readsCode (d : Device) := d.encode false ≠ d.encode true
def changesMove (d : Device) := ∀ x, d.motor false x ≠ d.motor true x
def inert (d : Device) := ∀ x, run d false x = run d true x
def clamped (d : Device) (_p code x : Bool) := d.motor code x

theorem mediated (d : Device) (h : obey d) : readsCode d ∧ changesMove d ∧ ¬ inert d ∧
    ∀ code x, clamped d false code x = clamped d true code x := by
  have diff : ∀ x, run d false x ≠ run d true x := by
    intro x
    rw [h,h]
    cases x <;> decide
  have r : readsCode d := fun e => diff false (congrArg (fun c => d.motor c false) e)
  refine ⟨r,?_,fun i => diff false (i false),fun _ _ => rfl⟩
  intro x e
  apply diff x
  unfold run
  cases d.encode false <;> cases d.encode true
  · rfl
  · exact e
  · exact e.symm
  · rfl

def diver : Device := ⟨Bool.not,fun c x => (!c) ^^ x⟩
def jammed : Device := ⟨fun _ => true,diver.motor⟩
def crossed : Device := ⟨id,diver.motor⟩

theorem calibration : obey diver ∧ inert jammed ∧ ¬ obey jammed ∧
    readsCode crossed ∧ changesMove crossed ∧ ¬ obey crossed := by
  have j : inert jammed := fun _ => rfl
  exact ⟨by unfold obey; decide,j,fun h => (mediated jammed h).2.2.1 j,
    by unfold readsCode; decide,by unfold changesMove; decide,fun h => by cases h false false⟩

inductive Piece where | sensor | muscle | pair deriving DecidableEq
def localPart (i j : Piece) := i ≠ .pair ∧ j = .pair
-- Direct access to the rule and production of the overt movement
-- are assessed at the interface of a specified piece.
def joins (d : Device) (i : Piece) :=
  (i ≠ .muscle ∧ readsCode d) ∧ (i ≠ .sensor ∧ changesMove d)

theorem whole (d : Device) (o : obey d) : joins d .pair ∧
    localPart .sensor .pair ∧ localPart .muscle .pair ∧
    (∀ i, localPart i .pair → ¬ joins d i) ∧ ¬ Divide (joins d) localPart := by
  have h := mediated d o
  have j : joins d .pair := ⟨⟨by decide,h.1⟩,by decide,h.2.1⟩
  have none : ∀ i, localPart i .pair → ¬ joins d i := by
    intro i p m
    cases i
    · exact m.2.1 rfl
    · exact m.1.1 rfl
    · exact p.1 rfl
  refine ⟨j,⟨by decide,rfl⟩,⟨by decide,rfl⟩,none,?_⟩
  intro recurs
  obtain ⟨i,hi,ji⟩ := recurs _ j
  exact none i hi ji

-- The directive is explicitly considered, with its transmission automatic.
def dive (d : Device) : Practice Bool Bool where
  before := fun r a => r = false ∧ a = true
  intelligent := fun a => a = true ∧ obey d
  knows := fun _ => True
  apt := fun p a => a = true ∧ p = true
  uses := fun p a => a = true ∧ p = true ∧ ¬ inert d
  considers := fun r p => r = false ∧ p = true
  steers := fun r a => r = false ∧ a = true ∧ ¬ inert d

theorem transmission (d : Device) (o : obey d) :
    joins d .pair ∧ ¬ Divide (joins d) localPart ∧
    (dive d).intelligent true ∧ (dive d).Intellectual ∧ (dive d).Explicit ∧
    ¬ (dive d).Selection ∧ ¬ (dive d).Legend := by
  have h := whole d o
  have t := (mediated d o).2.2.1
  have i : (dive d).intelligent true := ⟨rfl,o⟩
  have k : (dive d).Intellectual := by
    rintro a ⟨rfl,_⟩
    exact ⟨true,trivial,⟨rfl,rfl⟩,rfl,rfl,t⟩
  have e : (dive d).Explicit := by
    rintro a ⟨rfl,_⟩ p ⟨_,⟨_,rfl⟩,_⟩
    exact ⟨false,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,t⟩
  have early : Acc (dive d).before false := .intro _ fun _ b => by cases b.2
  have acc : Acc (dive d).before true := .intro _ fun r b => b.1.symm ▸ early
  have no := (dive d).regress i acc
  exact ⟨h.1,h.2.2.2.2,i,k,e,fun c => no ((dive d).bridges k e c),no⟩

theorem single : (∃ s : Practice Unit Unit, Require s Eq ∧ s.intelligent () ∧
    ¬ s.Legend ∧ ∀ x y, ¬ s.before x y) := by
  let s : Practice Unit Unit := ⟨fun _ _ => False,fun _ => True,fun _ => True,
    fun _ _ => True,fun _ _ => True,fun _ _ => True,fun _ _ => True⟩
  exact ⟨s,fun x _ => ⟨x,rfl,trivial,(),⟨trivial,trivial,trivial⟩,trivial,trivial⟩,
    trivial,s.regress (a := ()) trivial (.intro _ fun _ h => h.elim),fun _ _ h => h⟩

-- An interpreter who exports subdivision has to say which deeds are mixed,
-- what their proper parts do, and how they are dated.
theorem export_parts (s : Practice A P) (mixed : A → Prop) (part : A → A → Prop)
    (div : Divide mixed part) (coverage : ∀ a, s.intelligent a → mixed a)
    (role : ∀ r a, s.intelligent a → part r a → mixed r → Via s part r a)
    (date : ∀ r a, part r a → s.before r a) : s.Legend := by
  apply (anterior s).mp
  intro a i
  obtain ⟨r,p,m⟩ := div a (coverage a i)
  exact ⟨r,date r a p,(role r a i p m).2⟩

-- Remove dating alone. Every guide is a proper part in reversed Nat order.
def nested : Practice Nat Unit where
  before := fun _ _ => False
  intelligent := fun _ => True
  knows := fun _ => True
  apt := fun _ _ => True
  uses := fun _ _ => True
  considers := fun _ _ => True
  steers := fun r a => a < r

theorem undated : Divide (fun _ : Nat => True) (fun r a => a < r) ∧
    (∀ r a : Nat, a < r → Via nested (fun x y => y < x) r a) ∧
    nested.intelligent 0 ∧ ¬ nested.Legend :=
  ⟨fun n _ => ⟨n+1,Nat.lt_succ_self n,trivial⟩,
    fun _ _ e => ⟨e,trivial,(),⟨trivial,trivial,trivial⟩,trivial,e⟩,
    trivial,nested.regress (a := 0) trivial (.intro _ fun _ h => h.elim)⟩

theorem dated : Divide (fun _ : Nat => True) endless.before ∧ endless.Legend := by
  have d : Divide (fun _ : Nat => True) endless.before :=
    fun n _ => ⟨n+1,Nat.lt_succ_self n,trivial⟩
  refine ⟨d,?_⟩
  exact endless_model.2.2.2.1

-- Retest when faithful encoding suffices for access to the rule.
def encoded (d : Device) (i : Piece) :=
  (∀ p q, d.encode p = d.encode q → p = q) ∧ i ≠ .sensor ∧ changesMove d

theorem terminal (d : Device) (o : obey d) :
    encoded d .pair ∧ localPart .muscle .pair ∧ encoded d .muscle ∧
    (∀ i, ¬ localPart i .muscle) ∧ ¬ Divide (encoded d) localPart := by
  have h := mediated d o
  have inj : ∀ p q, d.encode p = d.encode q → p = q := by
    intro p q e
    cases p <;> cases q
    · rfl
    · exact (h.1 e).elim
    · exact (h.1 e.symm).elim
    · rfl
  have m : encoded d .muscle := ⟨inj,by decide,h.2.1⟩
  have term : ∀ i, ¬ localPart i .muscle := fun _ b => by cases b.2
  exact ⟨⟨inj,by decide,h.2.1⟩,⟨by decide,rfl⟩,m,term,
    fun div => by obtain ⟨i,p,_⟩ := div _ m; exact term i p⟩

-- Date the command at issue and the whole dive at completion.
-- Intelligence and consideration can each vary at the motor stage.
def execution (d : Device) (skill thought : Prop) : Practice Piece Bool where
  before := localPart
  intelligent := fun a => obey d ∧ (a = .pair ∨ (a = .muscle ∧ skill))
  knows := fun _ => True
  apt := fun p a => p = true ∧ a ≠ .sensor
  uses := fun p a => p = true ∧ encoded d a
  considers := fun r p => r = .muscle ∧ p = true ∧ thought
  steers := fun r a => r = .muscle ∧ a = .pair ∧ ¬ inert d

theorem one_step (d : Device) (o : obey d) (skill thought : Prop) :
    (execution d skill thought).Intellectual ∧
    (execution d skill thought).intelligent .pair ∧
    ((∃ r, (execution d skill thought).Guide r .pair) ↔ skill ∧ thought) ∧
    ¬ (execution d skill thought).Legend := by
  let s := execution d skill thought
  have h := terminal d o
  have i : s.intelligent .pair := ⟨o,.inl rfl⟩
  have acc : Acc localPart .pair :=
    .intro _ fun _ p => .intro _ fun _ q => (p.1 q.2).elim
  refine ⟨?_,i,?_,s.regress i acc⟩
  · rintro a ⟨_,rfl|⟨rfl,_⟩⟩
    · exact ⟨true,trivial,⟨rfl,by decide⟩,rfl,h.1⟩
    · exact ⟨true,trivial,⟨rfl,by decide⟩,rfl,h.2.2.1⟩
  · constructor
    · rintro ⟨r,⟨_,ir⟩,p,_,_,⟨rfl,_,ht⟩,_⟩
      exact ⟨(ir.resolve_left (by decide)).2,ht⟩
    · rintro ⟨sk,th⟩
      exact ⟨.muscle,⟨o,.inr ⟨rfl,sk⟩⟩,true,
        ⟨trivial,⟨rfl,by decide⟩,rfl,h.1⟩,h.2.1,⟨rfl,rfl,th⟩,rfl,rfl,(mediated d o).2.2.1⟩

theorem limited : (∀ n, 0 < n → ∃ r, strokes.Guide r n) ∧ ¬ strokes.Legend := by
  refine ⟨?_,shared.2.2.2.2⟩
  intro n hn
  cases n
  · exact (Nat.lt_irrefl _ hn).elim
  · exact ⟨0,shared.2.2.1 _⟩

def datedNest : Practice Nat Unit := {nested with before := fun r a => a < r}

theorem restore : (∀ r a : Nat, a < r → Via datedNest (fun x y => y < x) r a) ∧
    datedNest.intelligent 0 ∧ datedNest.Legend := by
  have v : ∀ r a : Nat, a < r → Via datedNest (fun x y => y < x) r a :=
    fun _ _ e => ⟨e,trivial,(),⟨trivial,trivial,trivial⟩,trivial,e⟩
  exact ⟨v,trivial,export_parts datedNest _ _ undated.1 (fun _ _ => trivial)
    (fun r a _ p _ => v r a p) (fun _ _ p => p)⟩

end Exchange

end Philosophy.Arguments.IntellectualistRegress
end
