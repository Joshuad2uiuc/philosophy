module

public import Philosophy.Arguments.FreeSpeech.Reconstruction

/-!
# Mill — The case for free speech

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.FreeSpeech

/-!
## Alternative premises

Can a listener always reach a correct answer after finitely many adaptive questions if all
reports together determine it?
-/

namespace Alternatives
open Reconstruction
abbrev World := Option Nat
def signal (i : Nat) (w : World) := match w with
  | none => false
  | some k => decide (k ≤ i)
def forum : Forum World Unit Nat Bool := ⟨fun _ => (),signal⟩
def answer (w : World) := w.isSome

theorem full : Answerable (view forum (fun _ => True)) answer := by
  rw [discussion_iff]
  intro x y obs ne
  cases x <;> cases y
  · exact (ne rfl).elim
  · rename_i k
    exact ⟨k,trivial,by simp [forum,signal]⟩
  · rename_i k
    exact ⟨k,trivial,by simp [forum,signal]⟩
  · exact (ne rfl).elim

-- The state may store the entire transcript. No depth bound is imposed.
variable {S : Type}
inductive Move (S : Type) where
  | stop (answer : Bool)
  | ask (speaker : Nat) (resume : Bool → S)

inductive Run (policy : S → Move S) (w : World) : S → Bool → Prop where
  | stop {s b} : policy s = .stop b → Run policy w s b
  | ask {s i cont b} : policy s = .ask i cont →
      Run policy w (cont (signal i w)) b → Run policy w s b

theorem replay {p : S → Move S} {s : S} {b : Bool} (r : Run p none s b) :
    ∃ n, ∀ k ≥ n, Run p (some k) s b := by
  induction r with
  | stop h => exact ⟨0, fun _ _ => .stop h⟩
  | @ask s i cont b h _ ih =>
    obtain ⟨n,all⟩ := ih
    refine ⟨n+i+1, fun k le => .ask h ?_⟩
    have eq : signal i (some k) = signal i none := by
      simp [signal,show ¬ k ≤ i by omega]
    rw [eq]
    exact all k (by omega)

theorem no_listener (p : S → Move S) (s : S) :
    ¬ ((∀ w, ∃ b, Run p w s b) ∧ ∀ w b, Run p w s b → b = answer w) := by
  rintro ⟨total,sound⟩
  obtain ⟨b,r⟩ := total none
  obtain ⟨k,h⟩ := replay r
  exact Bool.false_ne_true ((sound _ _ r).symm.trans (sound _ _ (h k (Nat.le_refl _))))

theorem bounded (n : Nat) (w : World) :
    signal n w = answer w ↔ ∀ k, w = some k → k ≤ n := by
  cases w <;> simp [signal,answer]

theorem positive (k : Nat) : signal k (some k) = true ∧
    ∀ w, signal k w = true → answer w = true := by
  refine ⟨by simp [signal], ?_⟩
  intro w
  cases w <;> simp [signal,answer]

open Exercise
def sparse (e : Exercise) := e = hardCase
def enriched (e : Exercise) := e = hardCase ∨ e = objection

theorem critic :
    Answerable (view doctrine sparse) (fun _ => true) ∧
    Answerable (view doctrine enriched) (fun _ => true) ∧
    ¬ understands sparse ∧ understands enriched := by
  refine ⟨(dogma _).1,(dogma _).1,?_,(dogma _).2.mpr ⟨.inl (.inr rfl),.inl rfl⟩⟩
  intro h
  have fail := ((dogma sparse).2.mp h).1
  simp [sparse] at fail

end Alternatives

/-!
## Boundary case

Can a bystander recover the critic’s share of the truth when the critic has permission to speak
but goes unheard?
-/

namespace Boundary

open Reconstruction

variable {W O M R A : Type}

-- First attempt. May the critic still speak?  An extra speaker repeats
-- the received report. Holding each contribution fixed recovers the rule.
inductive Voice where | critic | dominant
open Voice

def fixed : Forum Pair Pair Voice Pair :=
  ⟨sides.received, fun s => match s with
    | critic => sides.contribution ()
    | dominant => sides.received⟩

def admits (added : Bool) : Voice → Prop
  | critic => True
  | dominant => added = true

theorem unchanged (added : Bool) :
    Answerable (view fixed (admits added)) id := by
  apply (answer_iff ..).mpr
  intro x y h
  obtain ⟨base,reply⟩ := (same_view ..).mp h
  have left := congrArg Prod.fst base
  have right := congrArg Prod.snd (reply critic trivial)
  exact Prod.ext left right

-- A bystander sees the received side, any additional evidence, and
-- whether a reply was heard. The rule governing hearing is not displayed.
def heard (b : W → O) (d : W → M) (extra : W → A)
    (blocked : R → W → Bool) (p : R × W) : O × A × Option M :=
  (b p.2, extra p.2, if blocked p.1 p.2 then none else some (d p.2))

def old (b : W → O) (d : W → M) (w : W) := (b w,d w)

def keeps (b : W → O) (d : W → M) (extra : W → A)
    (blocked : R → W → Bool) : Prop :=
  ∀ q : W → Bool, Answerable (old b d) q →
    Answerable (heard b d extra blocked) (fun p => q p.2)

-- Only unheard replies can become ambiguous. Missing reports must
-- agree across possible rules, conditional on what else can be heard.
theorem missing_iff (b : W → O) (d : W → M) (extra : W → A)
    (blocked : R → W → Bool) :
    keeps b d extra blocked ↔
      ∀ r s x y, blocked r x = true → blocked s y = true →
        b x = b y → extra x = extra y → d x = d y := by
  constructor
  · classical
    intro ok r s x y hx hy hb ha
    let q := fun z => decide (d z = d x)
    have prev : Answerable (old b d) q := ⟨fun o => decide (o.2 = d x), fun _ => rfl⟩
    have h := (answer_iff ..).mp (ok q prev) (r,x) (s,y) (by simp [heard,hx,hy,hb,ha])
    simpa [q,eq_comm] using h
  intro agree q prev
  apply (answer_iff ..).mpr
  rintro ⟨r,x⟩ ⟨s,y⟩ eq
  apply (answer_iff ..).mp prev
  have hb : b x = b y := congrArg Prod.fst eq
  have ha : extra x = extra y := congrArg (fun z => z.2.1) eq
  refine Prod.ext hb ?_
  have h := congrArg (fun z => z.2.2) eq
  cases hx : blocked r x <;> cases hy : blocked s y <;> simp [heard,hx,hy] at h
  · exact h
  exact agree r s x y hx hy hb ha

-- Check the original two-part question, beyond binary queries.
theorem whole_iff [Nonempty O] [Nonempty M] (b : W → O) (d : W → M)
    (extra : W → A) (blocked : R → W → Bool) :
    Answerable (heard b d extra blocked) (fun p => old b d p.2) ↔
      keeps b d extra blocked := by
  constructor
  · rintro ⟨recover,h⟩ q ⟨rule,ok⟩
    exact ⟨rule ∘ recover,fun p => (congrArg rule (h p)).trans (ok p.2)⟩
  intro k
  apply (answer_iff ..).mpr
  rintro ⟨r,x⟩ ⟨s,y⟩ eq
  have hb : b x = b y := congrArg Prod.fst eq
  refine Prod.ext hb ?_
  have h := congrArg (fun z => z.2.2) eq
  cases hx : blocked r x <;> cases hy : blocked s y <;> simp [heard,hx,hy] at h
  · exact h
  exact (missing_iff ..).mp k r s x y hx hy hb (congrArg (fun z => z.2.1) eq)

abbrev report := sides.contribution ()
abbrev base := sides.received

-- Can the listener reconstruct the very same pair as in partial_truth?
def full (extra : Pair → A) (block : R → Pair → Bool) :=
  Answerable (heard base report extra block) Prod.snd

theorem return_iff (extra : Pair → A) (block : R → Pair → Bool) :
    full extra block ↔ keeps base report extra block := by
  rw [← whole_iff]
  unfold full
  constructor
  · rintro ⟨f,h⟩
    exact ⟨old base report ∘ f, fun p => congrArg (old base report) (h p)⟩
  rintro ⟨f,h⟩
  exact ⟨fun o => ((f o).1.1, (f o).2.2),
    fun p => congrArg (fun z => (z.1.1,z.2.2)) (h p)⟩

def deterrence (added : Bool) (_ : Unit) (_ : Pair) : Bool := added

def other (added : Bool) (w : Pair) : Option Pair :=
  if added then some (base w) else none

theorem still_heard (added : Bool) :
    (∀ r w, deterrence added r w = true ↔ admits added dominant) ∧
    full (other added) (fun _ : Unit => fun _ => false) := by
  refine ⟨fun _ _ => Iff.rfl, ?_⟩
  rw [return_iff,missing_iff]
  simp

theorem reversal :
    (∀ s, admits false s → admits true s) ∧ admits true critic ∧
    full (other false) (deterrence false) ∧ ¬ full (other true) (deterrence true) := by
  refine ⟨by rintro (_|_) _ <;> trivial, trivial, ?_, ?_⟩
  · rw [return_iff,missing_iff]
    simp [deterrence]
  intro h
  have bad := (answer_iff ..).mp h ((),false,false) ((),false,true) rfl
  exact (by decide : (false,false) ≠ (false,true)) bad

-- The rule blocks precisely those replies whose second bit equals r.
def selective (r : Bool) (w : Pair) := w.2 == r

theorem identified (r : Bool) :
    full base (fun _ : Unit => selective r) ∧
    (heard base report base (fun _ : Unit => selective r) ((),true,r)).2.2 = none := by
  rw [return_iff,missing_iff]
  constructor
  · intro _ _ x y hx hy _ _
    have h : x.2 = y.2 := (beq_iff_eq.mp hx).trans (beq_iff_eq.mp hy).symm
    simp [report,sides,h]
  simp [heard,selective]

theorem uncertain :
    ¬ full base selective ∧ Answerable (heard base report base selective)
      (fun p => p.2.1) := by
  constructor
  · intro h
    have bad := (answer_iff ..).mp h (false,false,false) (true,false,true) rfl
    exact (by decide : (false,false) ≠ (false,true)) bad
  exact ⟨fun z => z.1.1, fun _ => rfl⟩

-- An independent speaker reports agreement of the two parts. Alone
-- this leaves the pair open. Combined with the first it supplies the second.
def witness (w : Pair) : Bool := w.1 == w.2

theorem substitute_voice (block : R → Pair → Bool) :
    ¬ Answerable witness report ∧ full witness block := by
  constructor
  · intro h
    have bad := (answer_iff ..).mp h (false,false) (true,true) rfl
    exact (by decide : (false,false) ≠ (false,true)) bad
  rw [return_iff,missing_iff]
  rintro _ _ ⟨a,b⟩ ⟨c,d⟩ _ _ hb hw
  have hac : a = c := congrArg Prod.fst hb
  subst c
  cases a <;> cases b <;> cases d <;> first | rfl | contradiction

-- A separate question tests which of two objections bears on the case.
-- Either could support the same missing verdict. This is a stipulation.
abbrev Scene := Pair × Bool
def initial (w : Scene) := base w.1
def argument (w : Scene) := (report w.1,w.2)
def obstruct (r : Bool) (_ : Unit) (w : Scene) := selective r w.1
def assessment (a : Scene → A) (r : Bool) := heard initial argument a (obstruct r)

theorem reasons (r : Bool) :
    Answerable (old initial argument) id ∧
    Answerable (assessment initial r) (fun p => p.2.1) ∧
    ¬ Answerable (assessment initial r) (fun p => p.2.2) ∧
    Answerable (assessment Prod.snd r) Prod.snd := by
  have verdict (w : Scene) :
      (assessment initial r ((),w)).2.2.elim r (fun z => z.1.2) = w.1.2 := by
    rcases w with ⟨⟨a,b⟩,c⟩
    cases r <;> cases b <;> rfl
  refine ⟨⟨fun z => ((z.1.1,z.2.1.2),z.2.2), fun _ => rfl⟩,
    ⟨fun z => (z.1.1,z.2.2.elim r (fun v => v.1.2)), ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨⟩,w⟩
    exact Prod.ext rfl (verdict w)
  · intro h
    have bad := (answer_iff ..).mp h ((),(false,r),false) ((),(false,r),true)
      (by cases r <;> rfl)
    exact Bool.false_ne_true bad
  refine ⟨fun z => ((z.1.1,z.2.2.elim r (fun v => v.1.2)),z.2.1), ?_⟩
  rintro ⟨⟨⟩,⟨⟨a,b⟩,c⟩⟩
  cases r <;> cases b <;> rfl

-- An alternative source need only separate the objections on blocked cases.
theorem required_clue (r : Bool) (clue : Scene → A) :
    keeps initial argument clue (obstruct r) ↔
      ∀ a : Bool, clue ((a,r),false) ≠ clue ((a,r),true) := by
  rw [missing_iff]
  constructor
  · intro applies a same
    have bad := applies () () ((a,r),false) ((a,r),true)
      (by cases r <;> rfl) (by cases r <;> rfl) rfl same
    have clash := congrArg Prod.snd bad
    exact Bool.false_ne_true clash
  rintro sep _ _ ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ hx hy initialEq eq
  have br : b = r := beq_iff_eq.mp hx
  have er : e = r := beq_iff_eq.mp hy
  have ad := congrArg Prod.fst initialEq
  change a = d at ad
  subst d
  subst b
  subst e
  cases c <;> cases f
  · rfl
  · exact (sep a eq).elim
  · exact (sep a eq.symm).elim
  · rfl

end Boundary

/-!
## Related arguments

Does an audience with one good defense of a true opinion need to hear criticism of its teacher?
-/

namespace Exchange
open Reconstruction
variable {W O S M R : Type}

-- A reply can be sound in many worlds. Multiple replies may be sound.
def defensible (see : W → O) (ok : W → R → Prop) :=
  ∃ reply : O → R, ∀ w, ok w (reply (see w))
def compatible (see : W → O) (ok : W → R → Prop) :=
  ∀ x y, see x = see y → ∃ r, ok x r ∧ ok y r

theorem original [Nonempty R] (F : Forum W O S M) (C : S → Prop) (q : W → R) :
    defensible (view F C) (fun w r => r = q w) ↔
      ∀ x y, F.received x = F.received y → q x ≠ q y →
        ∃ s, C s ∧ F.contribution s x ≠ F.contribution s y :=
  discussion_iff F C q

theorem common [Nonempty R] (see : W → O) (ok : W → R → Prop) :
    defensible see ok ↔ ∀ x, ∃ r, ∀ y, see x = see y → ok y r := by
  constructor
  · rintro ⟨answer,sound⟩ x
    refine ⟨answer (see x),fun y eq => ?_⟩
    rw [eq]; exact sound y
  intro h
  classical
  have choice (o : O) : ∃ r, ∀ y, o = see y → ok y r := by
    by_cases live : ∃ x, see x = o
    · obtain ⟨x,rfl⟩ := live; exact h x
    exact ⟨Classical.choice inferInstance,fun y eq => False.elim (live ⟨y,eq.symm⟩)⟩
  exact ⟨fun o => Classical.choose (choice o),fun w => Classical.choose_spec (choice _) w rfl⟩

theorem pairs (see : W → O) (ok : W → R → Prop) :
    defensible see ok → compatible see ok := by
  rintro ⟨reply,g⟩ x y h
  exact ⟨reply (see x),g x,by rw [h]; exact g y⟩

theorem two (see : W → O) (ok : W → Bool → Prop) :
    defensible see ok ↔ compatible see ok := by
  refine ⟨pairs see ok,?_⟩
  intro h
  apply (common see ok).mpr
  intro x
  by_cases works : ∀ y, see x = see y → ok y false
  · exact ⟨false,works⟩
  have bad : ∃ y, see x = see y ∧ ¬ok y false := by
    apply Classical.byContradiction
    intro none
    exact works (fun y eq => Classical.byContradiction fun no => none ⟨y,eq,no⟩)
  obtain ⟨y,eq,wrong⟩ := bad
  refine ⟨true,fun z hz => ?_⟩
  obtain ⟨r,valid,last⟩ := h y z (eq.symm.trans hz)
  cases r
  · exact (wrong valid).elim
  exact last

inductive Reply where | a | b | c deriving DecidableEq, Inhabited
open Reply
def sound (bad r : Reply) := bad ≠ r
def bare (_ : Reply) := true

theorem three :
    Answerable bare (fun _ => true) ∧ compatible bare sound ∧ ¬defensible bare sound := by
  refine ⟨⟨id,fun _ => rfl⟩,?_,?_⟩
  · intro x y _
    by_cases fit : x ≠ a ∧ y ≠ a
    · exact ⟨a,fit⟩
    by_cases fit' : x ≠ b ∧ y ≠ b
    · exact ⟨b,fit'⟩
    exact ⟨c,by unfold sound; grind⟩
  rintro ⟨r,h⟩
  exact h (r true) rfl

inductive Voice where | expert | objector | rehearsal deriving DecidableEq
open Voice

-- The first reply is a. A true report flags its defect.
def challenge (bad : Reply) := decide (bad = a)
def forum (copy : Bool) : Forum Reply Bool Voice Bool :=
  ⟨bare,fun v w => match v with
  | expert => true
  | objector => challenge w
  | rehearsal => copy && challenge w⟩

def can (copy : Bool) (C : Voice → Prop) := defensible (view (forum copy) C) sound

theorem opportunity (copy : Bool) (C : Voice → Prop) :
    can copy C ↔ C objector ∨ (copy ∧ C rehearsal) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨r,good⟩ := (common _ _).mp h a
    apply good r _ rfl
    apply (same_view ..).mpr
    refine ⟨rfl,?_⟩
    intro i yes
    cases i with
    | expert => rfl
    | objector => exact False.elim (no (.inl yes))
    | rehearsal =>
      have n : copy ≠ true := fun cpy => no (.inr ⟨cpy,yes⟩)
      simp [forum,n]
  intro active
  have see : Answerable (view (forum copy) C) challenge := by
    apply (discussion_iff ..).mpr
    intro x y _ difference
    rcases active with yes | ⟨full,yes⟩
    · exact ⟨objector,yes,difference⟩
    exact ⟨rehearsal,yes,by simpa [forum,full] using difference⟩
  obtain ⟨flag,accurate⟩ := see
  refine ⟨fun report => if flag report then b else a, ?_⟩
  intro w
  simp only [accurate]
  cases w <;> unfold sound challenge <;> decide

theorem undisclosed (copy : Bool) :
    can copy (fun _ => True) ∧ ¬Answerable (view (forum copy) (fun _ => True)) id := by
  refine ⟨(opportunity ..).mpr (.inl trivial),?_⟩
  intro complete
  obtain ⟨s,_,diff⟩ := (discussion_iff ..).mp complete b c rfl (by decide)
  cases s <;> exact diff rfl

theorem comparison :
    ¬can false (fun i => i ≠ objector) ∧ can true (fun i => i ≠ objector) ∧
    can false (fun i => i = objector) ∧ ¬can true (fun i => i = expert) := by
  simp [opportunity]

-- The public hears the final answer. Which part of the private hearing
-- also needs to be available to verify the teacher's performance?
abbrev Hearing := Reply × Reply
def holds (w : Hearing) := decide (w.1 ≠ w.2)
def answer (w : Hearing) := w.2
def beginnings (w : Hearing) := (w.2,challenge w.1)
def revise (bad : Reply) : Reply := if challenge bad then b else a

theorem trained :
    (∀ w, holds (w, revise w)) ∧
    ¬Answerable answer holds ∧ ¬Answerable beginnings holds := by
  refine ⟨by intro w; cases w <;> decide,?_,?_⟩
  · intro known
    exact (by decide : holds (a,a) ≠ holds (b,a))
      ((answer_iff _ _).mp known (a,a) (b,a) rfl)
  intro known
  exact (by decide : holds (b,b) ≠ holds (c,b))
    ((answer_iff _ _).mp known (b,b) (c,b) rfl)

def cited (w : Hearing) := w.2 ≠ a → challenge w.1
abbrev Bound := {w : Hearing // cited w}

theorem permitted_switch :
    Answerable (fun w : Bound => beginnings w.val) (fun w => holds w.val) ∧
    ¬Answerable (fun w : Bound => answer w.val) (fun w => holds w.val) := by
  constructor
  · refine ⟨fun p => if p.2 then decide (p.1 ≠ a) else true,?_⟩
    rintro ⟨⟨bad, reply⟩,ok⟩
    unfold cited at ok
    cases bad <;> cases reply <;> simp [beginnings,holds,challenge] at * <;> exact Bool.noConfusion (ok (by decide))
  intro known
  let x : Bound := ⟨(a,a),fun n => (n rfl).elim⟩
  let y : Bound := ⟨(b,a),fun n => (n rfl).elim⟩
  exact (by decide : holds x.val ≠ holds y.val)
    ((answer_iff _ _).mp known x y rfl)

-- An independent check of the reply actually given. The critic can
-- produce a concrete defect, or report none. Assume no false criticism.
def examine (check : Hearing → Bool) : Forum Hearing Reply Unit Bool :=
  ⟨answer,fun _ => check⟩

theorem inspection (check : Hearing → Bool)
    (reliable : ∀ w, check w → holds w = false) :
    Answerable (view (examine check) (fun _ => True)) holds ↔
    ∀ w, holds w = false → check w := by
  constructor
  · intro solved w wrong
    have other : ∃ u, answer w = answer u ∧ holds u := by
      rcases w with ⟨x,y⟩
      cases y
      · exact ⟨(b,a),rfl,rfl⟩
      · exact ⟨(a,b),rfl,rfl⟩
      exact ⟨(a,c),rfl,rfl⟩
    obtain ⟨u,eq,good⟩ := other
    obtain ⟨_,_,diff⟩ := (discussion_iff ..).mp solved w u eq (by simp [wrong,good])
    have silent : check u ≠ true := fun h => by have := reliable _ h; simp [good] at this
    change check w ≠ check u at diff
    cases h : check w <;> grind
  intro complete
  apply (discussion_iff ..).mpr
  intro x y _ diff
  refine ⟨(),trivial,?_⟩
  change check x ≠ check y
  have a := reliable x
  have b' := reliable y
  have c' := complete x
  have d := complete y
  cases hx : holds x <;> cases hy : holds y <;> grind

def certified (check : Hearing → Bool) :=
  Answerable (view (examine check) (fun _ => True)) holds

theorem critics :
    certified (fun w => !(holds w)) ∧ ¬certified (fun _ => false) ∧
    certified holds ∧ ¬(∀ w, holds w → holds w = false) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply (inspection _ (by intro w; simp)).mpr
    intro w e
    simp [e]
  · intro h
    exact Bool.noConfusion ((inspection _ (fun _ bad => Bool.noConfusion bad)).mp h (a,a) rfl)
  · apply (discussion_iff ..).mpr
    exact fun _ _ _ ne => ⟨(),trivial,ne⟩
  exact fun h => Bool.noConfusion (h (a,b) rfl)

-- Public reliance with a known competent teacher. Contrast holding
-- the teacher's proposed answer fixed across hidden kinds of training.
def tutor (trained : Bool) (bad : Reply) := if trained then revise bad else a
def report (p : Bool × Reply) := tutor p.1 p.2
def checked (p : Bool × Reply) := holds (p.2,report p)

theorem private_training :
    Answerable (tutor true) (fun w => holds (w,tutor true w)) ∧
    ¬Answerable report checked ∧
    ¬Answerable (tutor true) id ∧
    defensible (tutor true) sound := by
  refine ⟨⟨fun _ => true,fun w => (trained.1 w).symm⟩,?_,?_,⟨id,?_⟩⟩
  · intro h
    exact (by decide : checked (true,b) ≠ checked (false,a))
      ((answer_iff _ _).mp h (true,b) (false,a) rfl)
  · intro h
    exact (by decide : b ≠ c) ((answer_iff _ _).mp h b c rfl)
  intro w
  cases w <;> unfold sound tutor revise challenge <;> decide

-- In the first version exactly one reply fails. Checking any final
-- proposal is then enough to repair it.
def next : Reply → Reply | a => b | b => c | c => a
def publicTest (w : Hearing) := (answer w, holds w)

theorem repairs : defensible publicTest (fun w r => sound w.1 r) := by
  refine ⟨fun p => if p.2 then p.1 else next p.1,?_⟩
  rintro ⟨bad,r⟩
  cases bad <;> cases r <;> simp [sound,publicTest,answer,holds,next]

theorem other_ground :
    ¬Answerable (fun x => publicTest (x, revise x)) (fun x => decide (x ≠ b)) := by
  intro given
  have h := (answer_iff _ _).mp given b c rfl
  simp at h

-- Reverse the multiplicity premise. Only one ground works in each case.
def valid (w : Hearing) := decide (w.1 = w.2)
def auditOnly (w : Hearing) := (w.2,valid w)

theorem exposed :
    Answerable auditOnly valid ∧
    (∃ w, valid w = true) ∧ (∃ w, valid w = false) ∧
    ¬Answerable answer valid ∧
    ¬defensible auditOnly (fun w r => r = w.1) := by
  refine ⟨⟨Prod.snd,fun _ => rfl⟩, ⟨(a,a),rfl⟩,⟨(b,a),rfl⟩,?_,?_⟩
  · intro h
    exact Bool.noConfusion ((answer_iff ..).mp h (a,a) (b,a) rfl)
  intro h
  obtain ⟨r,hb,hc⟩ := pairs _ _ h (b,a) (c,a) rfl
  exact (by decide : b ≠ c) (hb.symm.trans hc)

end Exchange

end Philosophy.Arguments.FreeSpeech
end
