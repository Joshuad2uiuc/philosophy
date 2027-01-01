module

public import Philosophy.Arguments.OpenQuestion.Reconstruction

/-!
# Moore — The open question argument

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.OpenQuestion

/-!
## Alternative premises

Can two individually open descriptive vocabularies jointly settle an evaluation?
-/

namespace Alternatives
open Reconstruction Reconstruction.Test
abbrev Pair := Bool × Bool
def live (_ : Pair) := True
def combined (p : Pair) (i : Nat) := if i = 0 then p.1 else p.2
def left (p : Pair) (_ : Nat) := p.1
def right (p : Pair) (_ : Nat) := p.2
def approve (p : Pair) := p.1 == p.2

theorem individual :
    AlwaysOpen live left approve ∧ AlwaysOpen live right approve := by
  constructor
  · apply (open_iff _ _ _).mpr
    intro m x _ b
    exact ⟨(x.1,if b then x.1 else !x.1), trivial, fun _ _ => rfl,
      by cases x with | mk a d => cases a <;> cases b <;> rfl⟩
  · apply (open_iff _ _ _).mpr
    intro m x _ b
    exact ⟨(if b then x.2 else !x.2,x.2), trivial, fun _ _ => rfl,
      by cases x with | mk a d => cases d <;> cases b <;> rfl⟩

def tree (G : Pair → Bool) :=
  ask 0 (ask 1 (answer (G (true,true))) (answer (G (true,false))))
        (ask 1 (answer (G (false,true))) (answer (G (false,false))))

theorem joint (G : Pair → Bool) : Expresses live combined G (tree G) := by
  rintro ⟨a,b⟩ _
  cases a <;> cases b <;> rfl

theorem no_separate :
    (¬ ∃ q, Expresses live left approve q) ∧
    (¬ ∃ q, Expresses live right approve q) ∧
    Expresses live combined approve (tree approve) :=
  ⟨moore ⟨(true,true),trivial⟩ individual.1,
   moore ⟨(true,true),trivial⟩ individual.2, joint approve⟩

theorem restricted :
    Expresses (fun p => p.2 = true) left approve (ask 0 (answer true) (answer false)) ∧
    (∃ p : Pair, p.2 = true ∧ approve p = true) ∧
    (∃ p : Pair, p.2 = true ∧ approve p = false) ∧
    ¬ Expresses live left approve (ask 0 (answer true) (answer false)) := by
  refine ⟨?_, ⟨(true,true),rfl,rfl⟩, ⟨(false,true),rfl,rfl⟩,
    fun h => no_separate.1 ⟨_,h⟩⟩
  rintro ⟨a,b⟩ h
  change b = true at h
  subst b
  cases a <;> rfl

end Alternatives

/-!
## Boundary case

If wanting to want something tracks its goodness, does the same test work on the wish itself?
-/

namespace Boundary
open Reconstruction Reconstruction.Test

/-- One record contains desires and assessments at each order.
    A reapplication chooses the double desire as the next subject. -/
structure Record where
  wants : Nat → Bool
  judges : Nat → Bool

def atDepth (s : Record) (n : Nat) : Record :=
  ⟨fun i => s.wants (2*n+i),fun i => s.judges (2*n+i)⟩

def answerHere (s : Record) := s.judges 0
def q : Test := Desire.proposal 0
def Closed (C : Record → Prop) := ∀ s, C s → C (atDepth s 1)
def Reused (C : Record → Prop) (t : Test) :=
  ∀ s, C s → ∀ n, value Record.wants (atDepth s n) t = answerHere (atDepth s n)

theorem fourth (s : Record) :
    value Record.wants s q = s.wants 2 ∧
    value Record.wants (atDepth s 1) q = s.wants 4 := by
  simp [q,Desire.proposal,value,atDepth]

theorem closure {C : Record → Prop} (closed : Closed C) (t : Test) :
    Expresses C Record.wants answerHere t ↔ Reused C t := by
  have root (s : Record) : atDepth s 0 = s := by simp [atDepth]
  constructor
  · intro h s live n
    apply h
    induction n with
    | zero => rw [root]; exact live
    | succ n ih =>
      have e : atDepth (atDepth s n) 1 = atDepth s (n+1) := by
        simp [atDepth,Nat.mul_add,Nat.add_assoc]
      rw [← e]
      exact closed _ ih
  · intro h s live
    simpa only [root] using h s live 0

def sheet (bound : Nat) (b : Bool) : Record :=
  ⟨fun _ => b, fun i => if i ≤ 2 * bound then b else !b⟩

def sample (bound : Nat) (s : Record) := ∃ b, s = sheet bound b

theorem delayed (bound : Nat) :
    (∀ s, sample bound s → ∀ n, n ≤ bound →
      value Record.wants (atDepth s n) q = answerHere (atDepth s n)) ∧
    (∀ s, sample bound s →
      value Record.wants (atDepth s (bound+1)) q ≠ answerHere (atDepth s (bound+1))) := by
  constructor
  · rintro _ ⟨b,rfl⟩ n h
    rw [(fourth _).1]
    simp [atDepth,sheet,answerHere,show 2*n ≤ 2*bound by omega]
  · rintro _ ⟨b,rfl⟩
    rw [(fourth _).1]
    cases b <;> simp [atDepth,sheet,answerHere,show ¬ 2*(bound+1) ≤ 2*bound by omega]

abbrev Point := Record × Nat
def facts (p : Point) := (atDepth p.1 p.2).wants
def grade (p : Point) := answerHere (atDepth p.1 p.2)
def admitted (bound : Nat) (p : Point) := sample bound p.1

theorem reindex (p : Point) (t : Test) :
    value facts p t = value Record.wants (atDepth p.1 p.2) t := by
  induction t with
  | answer => rfl
  | ask _ _ _ ih jh => simp only [value,ih,jh,facts]

theorem separate (bound n : Nat) :
    ∃ t, Expresses (fun p => admitted bound p ∧ p.2 = n) facts grade t := by
  refine ⟨if n ≤ bound then q else ask 2 (answer false) (answer true), ?_⟩
  rintro ⟨s,i⟩ ⟨⟨b,e⟩,h⟩
  change i = n at h
  change s = sheet bound b at e
  subst i s
  by_cases k : n ≤ bound
  · rw [ite_eq_left k,reindex]
    exact (delayed bound).1 _ ⟨b,rfl⟩ n k
  · rw [ite_eq_right k]
    cases b <;> simp [value,grade,answerHere,facts,atDepth,sheet,
      show ¬ 2*n ≤ 2*bound by omega]

theorem uniform (bound : Nat) :
    AlwaysOpen (admitted bound) facts grade ∧
    ¬ ∃ t, Reused (sample bound) t := by
  have h : AlwaysOpen (admitted bound) facts grade := by
    apply (open_iff ..).mpr
    rintro m ⟨s,n⟩ ⟨b,e⟩ desired
    change s = sheet bound b at e
    subst s
    by_cases same : b = desired
    · exact ⟨(sheet bound b,0),⟨b,rfl⟩,fun _ _ => rfl,by
        simp [grade,answerHere,atDepth,sheet,same]⟩
    · refine ⟨(sheet bound b,bound+1),⟨b,rfl⟩,fun _ _ => rfl,?_⟩
      cases b <;> cases desired <;> simp_all [grade,answerHere,atDepth,sheet,
        show ¬ 2*(bound+1) ≤ 2*bound by omega]
  refine ⟨h,?_⟩
  rintro ⟨t,ok⟩
  exact moore (C:=admitted bound) (A:=facts) (G:=grade)
    ⟨(sheet bound true,0),true,rfl⟩ h ⟨t,fun p hp => (reindex p t).trans (ok _ hp p.2)⟩

def coherent (s : Record) := ∀ i, s.judges i = s.wants (i+2)

theorem worlds :
    Closed coherent ∧ Reused coherent q ∧
    (∀ b, ∃ s, coherent s ∧ answerHere s = b) ∧
    ¬ Expresses Desire.supposition Desire.wants (fun s => Desire.good s 0) q := by
  have c : Closed coherent := by
    intro s h i
    exact (h (2*1+i)).trans (congrArg s.wants (Nat.add_assoc _ _ _))
  refine ⟨c,(closure c q).mp ?_,fun b => ⟨⟨fun _ => b,fun _ => b⟩,fun _ => rfl,rfl⟩,
    Desire.synthetic.2.2.2⟩
  intro s h
  exact (fourth s).1.trans (h 0).symm

/-- Supply one additional structural cue. Assume the original subject
    is not a desire, and every shift produces a desire. -/
def marked (p : Point) : Nat → Bool
  | 0 => decide (0 < p.2)
  | i+1 => facts p i

def qualified : Test :=
  ask 0 (ask 3 (answer false) (answer true)) (ask 3 (answer true) (answer false))

theorem supplement :
    Expresses (admitted 0) marked grade qualified ∧
    ¬ ∃ t, Expresses (admitted 1) marked grade t := by
  constructor
  · rintro ⟨s,n⟩ ⟨b,e⟩
    change s = sheet 0 b at e
    subst s
    cases n <;> cases b <;> simp [qualified,value,marked,facts,grade,answerHere,atDepth,sheet]
  · apply (no_analysis ..).mpr
    intro n
    refine ⟨(sheet 1 true,1),(sheet 1 true,2),⟨true,rfl⟩,⟨true,rfl⟩,?_,?_⟩
    · intro i _
      cases i <;> rfl
    · exact Bool.noConfusion

theorem immediate_failure :
    value Record.wants (sheet 0 true) q = true ∧
    answerHere (sheet 0 true) = true ∧
    value Record.wants (atDepth (sheet 0 true) 1) q = true ∧
    answerHere (atDepth (sheet 0 true) 1) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Hold every desire answer fixed. A tag asks whether the subject has
    exactly i double-desire embeddings. There is one tag per depth. -/
def tag (n i : Nat) := decide (n = i)
def allDepths (_ : Nat) := True
def eventual (g : Nat → Bool) := ∃ m, ∀ n, m ≤ n → g n = g m

theorem tag_boundary (g : Nat → Bool) :
    (∃ q, Expresses allDepths tag g q) ↔ eventual g := by
  rw [expressive_iff]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,fun n big => h n m trivial trivial ?_⟩
    intro i lt
    simp [tag,show n ≠ i by omega,show m ≠ i by omega]
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    intro x y _ _ same
    by_cases a : x < m
    · have e : y = x := of_decide_eq_true ((same x a).symm.trans (by exact decide_eq_true rfl))
      rw [e]
    by_cases b : y < m
    · have e : x = y := of_decide_eq_true ((same y b).trans (by exact decide_eq_true rfl))
      rw [e]
    exact (h x (by omega)).trans (h y (by omega)).symm

theorem exact_depth (g : Nat → Bool) :
    (∀ x y, (∀ i, tag x i = tag y i) → g x = g y) ∧
    (∀ n, ∃ q, Expresses (fun i => i = n) tag g q) ∧
    ¬AlwaysOpen allDepths tag g := by
  have detect (x y) (h : tag y x = true) : y = x := of_decide_eq_true h
  refine ⟨fun x y e => congrArg g (detect y x ((e y).trans (decide_eq_true rfl))),
    fun n => ⟨answer (g n),fun _ h => congrArg g (Eq.symm h)⟩,?_⟩
  intro op
  obtain ⟨y,_,same,h⟩ := (open_iff ..).mp op 1 0 trivial (!(g 0))
  have e := detect 0 y ((same 0 (by decide)).symm.trans (decide_eq_true rfl))
  rw [e] at h
  cases v : g 0 <;> rw [v] at h <;> contradiction

def alternate (n : Nat) := decide (n % 2 = 0)
theorem alternating : ¬ ∃ t, Expresses allDepths tag alternate t := by
  intro h
  obtain ⟨m,k⟩ := (tag_boundary _).mp h
  have e := (k (2*m) (by omega)).trans (k (2*m+1) (by omega)).symm
  simp [alternate,show (2*m+1)%2 = 1 by omega] at e
end Boundary

/-!
## Related arguments

Can desiring an object provide evidence of its goodness even while Moore’s question remains
open?
-/

namespace Exchange
open Reconstruction

open Test
structure Case where
  wants : Bool
  wantsTwice : Bool
  verdict : Bool
def facts (s : Case) (d : Nat) : Bool :=
  if d = 1 then s.wants else if d = 2 then s.wantsTwice else false
def actual := ask 1 (answer true) (answer false)
def doubleWish := Desire.proposal 0
def indicates (C : Case → Prop) (q : Test) :=
  ∀ s, C s → value facts s q = true → s.verdict = true

theorem meanings (s : Case) :
    value facts s actual = s.wants ∧ value facts s doubleWish = s.wantsTwice := by
  simp [facts,actual,value,doubleWish,Desire.proposal]

def free (_ : Case) := True
def sound (s : Case) := s.wants = true → s.verdict = true
def identityWorld (s : Case) := s.wants = s.verdict

theorem unrestricted :
    AlwaysOpen free facts Case.verdict ∧
    ¬indicates free actual ∧ ¬indicates free doubleWish ∧
    ¬∃ q, Expresses free facts Case.verdict q := by
  have h : AlwaysOpen free facts Case.verdict :=
    (open_iff ..).mpr (fun _ s _ b => ⟨{s with verdict := b},True.intro,fun _ _ => rfl,rfl⟩)
  exact ⟨h,fun r => Bool.noConfusion (r ⟨true,true,false⟩ True.intro rfl),
    fun r => Bool.noConfusion (r ⟨true,true,false⟩ True.intro rfl),
    moore ⟨⟨true,true,true⟩,True.intro⟩ h⟩

theorem sufficient :
    indicates sound actual ∧ (∃ s, sound s ∧ value facts s actual = true) ∧
    Open sound facts Case.verdict doubleWish ∧
    ¬ AlwaysOpen sound facts Case.verdict ∧
    ¬∃ q, Expresses sound facts Case.verdict q := by
  have r : indicates sound actual := fun s h t => h ((meanings s).1.symm.trans t)
  have ok : sound ⟨true,true,true⟩ := fun _ => rfl
  have no : ∀ v, sound ⟨false,true,v⟩ := fun _ h => Bool.noConfusion h
  refine ⟨r,⟨_,ok,rfl⟩,⟨⟨_,ok,rfl,rfl⟩,⟨_,no false,rfl,rfl⟩⟩,?_,(no_analysis ..).mpr ?_⟩
  · intro a
    obtain ⟨s,c,t,f⟩ := (a actual ⟨_,ok,rfl⟩).2
    exact Bool.noConfusion ((r _ c t).symm.trans f)
  · exact fun _ => ⟨_,_,no false,no true,fun _ _ => rfl,Bool.noConfusion⟩

theorem synthetic :
    Expresses identityWorld facts Case.verdict actual ∧
    Open identityWorld facts Case.verdict doubleWish ∧
    ¬ Expresses free facts Case.verdict actual ∧
    ¬∃ t, Expresses Desire.supposition Desire.wants (fun s => Desire.good s 2) t :=
  ⟨fun s h => (meanings s).1.trans h,
    ⟨⟨⟨true,true,true⟩,rfl,rfl,rfl⟩,⟨⟨false,true,false⟩,rfl,rfl,rfl⟩⟩,
    fun h => unrestricted.2.2.2 ⟨_,h⟩,Desire.nested.2.2.2⟩

-- Compare counts of approved and rejected cases without dividing by a base rate.
abbrev Weights := Case → Nat
def live (w : Weights) (s : Case) := 0 < w s
def cell (w : Weights) (q : Test) (b v : Bool) :=
  let mass := fun a e => if value facts ⟨a,e,v⟩ q = b then w ⟨a,e,v⟩ else 0
  mass true true + mass true false + mass false true + mass false false
abbrev evidence (w : Weights) (q : Test) :=
  0 < cell w q true true + cell w q true false ∧
  0 < cell w q false true + cell w q false false ∧
  cell w q true true * cell w q false false >
    cell w q true false * cell w q false true

theorem full_support (w : Weights) (h : ∀ s, 0 < w s) :
    AlwaysOpen (live w) facts Case.verdict ∧
    ¬∃ q, Expresses (live w) facts Case.verdict q := by
  have eq : live w = free := funext (fun s => propext ⟨fun _ => True.intro,fun _ => h s⟩)
  rw [eq]
  exact ⟨unrestricted.1,unrestricted.2.2.2⟩

-- Symmetric weights on agreement with first-order desire.
def sample (agree err : Nat) (s : Case) :=
  if s.wants = s.verdict then agree else err

theorem reliability (a e : Nat) (pa : 0 < a) (pe : 0 < e) :
    AlwaysOpen (live (sample a e)) facts Case.verdict ∧
    (evidence (sample a e) actual ↔ e < a) ∧
    ¬ evidence (sample a e) doubleWish := by
  have pos : ∀ s, 0 < sample a e s := by intro s; unfold sample; split <;> assumption
  refine ⟨(full_support _ pos).1,?_,?_⟩
  · simp [evidence,cell,actual,value,facts,sample]
    constructor
    · intro k
      apply Classical.byContradiction
      intro ha
      have l : a+a ≤ e+e := by omega
      have := Nat.mul_le_mul l l
      omega
    · intro k
      have l : e+e < a+a := by omega
      exact ⟨by omega,by omega,Nat.mul_lt_mul_of_lt_of_lt l l⟩
  · simp [evidence,cell,doubleWish,Desire.proposal,value,facts,sample,Nat.mul_comm]

def selected (b : Bool) (w : Weights) (s : Case) :=
  if s.wantsTwice = b then w s else 0
def reversed := ask 1 (answer false) (answer true)
def mixed (s : Case) :=
  match s.wantsTwice,s.wants,s.verdict with
  | true,true,true => 80 | true,true,false => 20
  | true,false,true => 9 | true,false,false => 1
  | false,true,true => 1 | false,true,false => 9
  | false,false,true => 20 | false,false,false => 80

theorem conditional :
    AlwaysOpen (live mixed) facts Case.verdict ∧
    evidence mixed actual ∧ evidence mixed doubleWish ∧
    ∀ b, evidence (selected b mixed) reversed ∧ ¬evidence (selected b mixed) actual ∧
      AlwaysOpen (live (selected b mixed)) facts Case.verdict := by
  have pos : ∀ s, 0 < mixed s := by
    rintro ⟨a,e,v⟩
    cases a <;> cases e <;> cases v <;> decide
  refine ⟨(full_support _ pos).1,by decide,by decide,fun b => ?_⟩
  refine ⟨by cases b <;> decide,by cases b <;> decide,(open_iff ..).mpr ?_⟩
  intro n s h v
  refine ⟨{s with verdict := v},?_,fun _ _ => rfl,rfl⟩
  unfold live selected at *
  split at h
  · rename_i e
    simp [e,pos]
  · omega

theorem agreement_only (a : Nat) (ha : 0 < a) :
    Expresses (live (sample a 0)) facts Case.verdict actual ∧
    (∃ s, live (sample a 0) s ∧ s.verdict = true) ∧
    (∃ s, live (sample a 0) s ∧ s.verdict = false) := by
  refine ⟨?_,⟨⟨true,false,true⟩,ha,rfl⟩,⟨⟨false,true,false⟩,ha,rfl⟩⟩
  intro s h
  rw [(meanings s).1]
  unfold live sample at h
  split at h
  · assumption
  · omega

theorem same_pair :
    (∀ w, w = sample 3 1 ∨ w = sample 1 3 →
      (∀ s, live w s) ∧
      (∃ a b, live w a ∧ live w b ∧ a.wants = true ∧ a.wantsTwice = true ∧
        (∀ n, Same facts n a b) ∧ a.verdict = true ∧ b.verdict = false)) ∧
    evidence (sample 3 1) actual ∧ ¬ evidence (sample 1 3) actual ∧
    evidence (sample 1 3) reversed := by
  refine ⟨?_,by decide,by decide,by decide⟩
  intro w h
  have all : ∀ s, live w s := by
    intro s
    rcases h with rfl | rfl <;> unfold live sample <;> split <;> decide
  exact ⟨all,⟨true,true,true⟩,⟨true,true,false⟩,all _,all _,rfl,rfl,fun _ _ _ => rfl,rfl,rfl⟩
end Exchange

end Philosophy.Arguments.OpenQuestion
end
