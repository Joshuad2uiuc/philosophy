module

public import Philosophy.Arguments.TestimonialInjustice.Reconstruction

/-!
# Fricker — Testimonial injustice

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.TestimonialInjustice

/-!
## Alternative premises

When does removing one prejudice reveal a loss that joint repair exposes?
-/

namespace Alternatives
open Reconstruction
structure Scores where
  actual : Nat
  left : Nat
  right : Nat
  joint : Nat
  due : Nat

def episode (s : Scores) (r : Nat) : Episode := ⟨s.actual,r,s.joint,s.due⟩
def lost (s : Scores) (r t : Nat) := Withheld (fun n (_ : Unit) => t ≤ n) (episode s r)
def localLoss (s : Scores) (t : Nat) := lost s s.left t ∨ lost s s.right t
def allAccept (s : Scores) := 2 ≤ s.actual ∧ 2 ≤ s.left ∧ 2 ≤ s.right ∧ 2 ≤ s.joint
def capped : Scores := ⟨2,2,2,4,4⟩
def additive : Scores := ⟨2,3,3,4,4⟩

theorem crossing (s : Scores) (r t : Nat) :
    lost s r t ↔ s.actual < t ∧ t ≤ s.due ∧ t ≤ r := by
  simp [lost,Withheld,episode]
  omega

theorem controls :
    allAccept capped ∧ allAccept additive ∧
    lost capped capped.joint 3 ∧ ¬localLoss capped 3 ∧
    lost additive additive.joint 3 ∧ localLoss additive 3 ∧
    additive.joint + additive.actual = additive.left + additive.right ∧
    lost additive additive.joint 4 ∧ ¬localLoss additive 4 := by
  simp [allAccept,localLoss,crossing,capped,additive]

theorem half_gain (s : Scores)
    (noSynergy : s.joint + s.actual ≤ s.left + s.right)
    (joint : Withheld degree (episode s s.joint)) :
    localLoss s (s.actual + 1) ∧
    (s.joint + s.actual ≤ 2*s.left ∨ s.joint + s.actual ≤ 2*s.right) := by
  have h := bounds degree full_standing.1 _ joint
  simp only [episode,Deficit,LocalDrop] at h
  rw [localLoss,crossing,crossing]
  omega

theorem all_thresholds (s : Scores) :
    (∀ t, lost s s.joint t → localLoss s t) ↔
    min s.joint s.due ≤ max s.actual (max s.left s.right) := by
  simp only [localLoss,crossing]
  constructor
  · intro h
    specialize h (min s.joint s.due)
    omega
  · intro h t ht
    omega
def stretch (n : Nat) := if n < 4 then n else n + 5
def relabel (s : Scores) : Scores :=
  ⟨stretch s.actual,stretch s.left,stretch s.right,stretch s.joint,stretch s.due⟩

theorem units :
    (∀ s r t, lost (relabel s) (stretch r) (stretch t) ↔ lost s r t) ∧
    (relabel additive).joint + (relabel additive).actual >
      (relabel additive).left + (relabel additive).right := by
  constructor
  · intro s r t
    rw [crossing,crossing]
    simp only [relabel,stretch]
    grind
  · decide
end Alternatives

/-!
## Boundary case

Can a single credibility grade track a lost hearing and credit for distinct contributions?
-/

namespace Boundary
open Reconstruction

inductive Contact where
  | absent
  | clue (n : Nat)
  | heard (n : Nat)
open Contact

def weight : Contact → Nat
  | absent => 0
  | clue n | heard n => n
def consulted : Contact → Nat
  | absent => 0
  | _ => 1
def voice : Contact → Prop
  | heard _ => True
  | _ => False
def standing : Contact → Nat
  | heard n => n+1
  | _ => 0

structure Trace (X : Type) where
  actual : X
  repaired : X
  clean : X
  due : X
variable {X : Type}

def project (f : X → Nat) (t : Trace X) : Episode :=
  ⟨f t.actual, f t.repaired, f t.clean, f t.due⟩
def missing (p : X → Prop) (t : Trace X) : Prop :=
  p t.due ∧ p t.repaired ∧ ¬p t.actual
def lost (f : X → Nat) (t : Trace X) := Withheld degree (project f t)

theorem comparison (f : X → Nat) (t : Trace X) :
    lost f t ↔ f t.actual < f t.due ∧ f t.actual < f t.repaired :=
  (recognition_iff degree).mpr full_standing _

theorem shifted (t : Trace Contact) :
    lost standing t ↔ missing voice t ∨
      ∃ n, missing (fun x => voice x ∧ n < weight x) t := by
  rw [comparison]
  have hv : ∀ x, voice x ↔ 0 < standing x := by
    intro x
    cases x <;> simp [voice,standing]
  have hp : ∀ n x, (voice x ∧ n < weight x) ↔ n+1 < standing x := by
    intro n x
    cases x <;> simp [voice,weight,standing]
  unfold missing
  simp only [hp]
  simp only [hv]
  constructor
  · intro h
    cases he : standing t.actual with
    | zero => left; omega
    | succ k => right; exact ⟨k, by omega, by omega, by omega⟩
  · rintro (h|⟨n,h⟩) <;> omega

def full (e : Episode) : Trace Contact :=
  ⟨heard e.actual, heard e.repaired, heard e.clean, heard e.due⟩

theorem return_to_reports (e : Episode) :
    (lost standing (full e) ↔ Withheld degree e) ∧
    (lost weight (full e) ↔ Withheld degree e) := by
  simp only [comparison,(recognition_iff degree).mpr full_standing,
    Deficit,LocalDrop,full,standing,weight,Nat.succ_lt_succ_iff, and_self]

def denied : Trace Contact := ⟨absent, heard 0, heard 0, heard 0⟩
def unavailable : Trace Contact := ⟨absent, absent, absent, absent⟩
def courtesy : Trace Contact := ⟨absent, heard 0, absent, absent⟩
def regular := full ⟨2,2,2,2⟩
def roster (s : Trace Contact) (first : Bool) := if first then regular else s

theorem two_speakers :
    (∀ b, (roster denied b).actual = (roster unavailable b).actual) ∧
    (∀ b, project weight (roster denied b) = project weight (roster unavailable b)) ∧
    lost standing (roster denied false) ∧
    (∀ b, ¬lost standing (roster unavailable b)) ∧
    ¬lost weight denied ∧ ¬lost standing courtesy := by
  simp only [comparison]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro b; cases b <;> rfl
  · intro b; cases b <;> rfl
  · decide
  · intro b; cases b <;> decide
  · decide
  · decide

def accent : Episode := ⟨2,3,3,3⟩
def excess : Episode := ⟨2,3,2,2⟩
theorem accent_test :
    degree accent.actual 2 ∧ degree accent.repaired 2 ∧
    lost standing (full accent) ∧ ¬lost standing (full excess) ∧
    ¬missing voice (full accent) := by
  simp [degree,comparison,full,standing,voice,missing,accent,excess]

def instrumental : Trace Contact := ⟨clue 2, heard 2, heard 2, heard 2⟩
theorem consultation :
    project weight instrumental = project weight regular ∧
    project consulted instrumental = project consulted regular ∧
    missing voice instrumental ∧ lost standing instrumental ∧
    ¬lost standing regular := by
  refine ⟨rfl,rfl,?_⟩
  simp [missing,comparison,standing,voice,instrumental,regular,full]

/-- Invitations may depend on both topic-specific prior trust and availability. -/
def invite (available : Bool) (trust : Nat) : Contact :=
  if available && decide (2 ≤ trust) then heard 2 else absent
def invited (a b d : Bool) (e : Episode) : Trace Contact :=
  ⟨invite a e.actual,invite b e.repaired,invite d e.clean,invite d e.due⟩

theorem preemption (a b d : Bool) (e : Episode) :
    missing voice (invited a b d e) ↔
      (d ∧ 2 ≤ e.due) ∧ (b ∧ 2 ≤ e.repaired) ∧ ¬(a ∧ 2 ≤ e.actual) := by
  have h (x : Bool) (n : Nat) : voice (invite x n) ↔ x ∧ 2 ≤ n := by
    unfold invite
    split <;> simp_all [voice]
  simp only [missing,invited,h]

theorem caution :
    let prior : Episode := ⟨1,2,2,2⟩
    let stable : Episode := ⟨2,2,2,2⟩
    invited true true true prior = invited false true true stable ∧
    missing voice (invited true true true prior) ∧
    Withheld degree prior ∧ ¬Withheld degree stable ∧
    ¬missing voice (invited true true true accent) := by
  refine ⟨rfl,?_⟩
  simp [preemption,(recognition_iff degree).mpr full_standing,Deficit,LocalDrop,accent]

/-- An exchange with an informant. Two claims can matter independently. -/
structure Pair where
  routine : Bool
  correction : Bool

def count (x : Pair) := x.routine.toNat + x.correction.toNat
def miss (t : Trace Pair) :=
  missing (fun x => x.routine = true) t ∨ missing (fun x => x.correction = true) t
def noneGiven : Pair := ⟨false,false⟩
def detail : Pair := ⟨true,false⟩
def revision : Pair := ⟨false,true⟩
def both : Pair := ⟨true,true⟩
def probe (due repaired : Pair) : Trace Pair :=
  ⟨noneGiven,repaired,due,due⟩
def included (x y : Pair) := (x.routine → y.routine) ∧ (x.correction → y.correction)
def upwards (t : Trace Pair) := included t.actual t.repaired ∧ included t.actual t.due

theorem unmatched :
    (∀ x y, upwards (probe x y)) ∧ miss (probe detail detail) ∧
    miss (probe revision revision) ∧ ¬miss (probe detail revision) ∧
    lost count (probe detail revision) := by
  simp [upwards,included,probe,noneGiven,miss,missing,detail,revision,comparison,count]

theorem no_scale {Act : Type} (q : Nat → Act → Prop) (h : Nested q)
    (f : Pair → Nat) :
    ¬∀ t, upwards t → (miss t ↔ Withheld q (project f t)) := by
  intro exactScale
  obtain ⟨up,hd,hr,hm,_⟩ := unmatched
  obtain ⟨a,ha,_,hna⟩ := (exactScale _ (up _ _)).mp hd
  obtain ⟨b,hb,_,hnb⟩ := (exactScale _ (up _ _)).mp hr
  apply hm
  apply (exactScale _ (up detail revision)).mpr
  rcases Nat.le_total (f detail) (f revision) with hl|hl
  · exact ⟨a,ha,h _ _ hl a ha,hna⟩
  · exact ⟨b,h _ _ hl b hb,hb,hnb⟩

def ordered (x : Pair) := x.correction → x.routine

theorem chain (t : Trace Pair) (ha : ordered t.actual)
    (hr : ordered t.repaired) (hd : ordered t.due) :
    miss t ↔ lost count t := by
  rw [comparison]
  rcases t with ⟨⟨a,b⟩,⟨c,d⟩,_,⟨e,f⟩⟩
  simp only [miss,missing,count,ordered] at *
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp_all

theorem calibrated_repair (t : Trace Pair) (up : upwards t) (same : t.due = t.repaired) :
    miss t ↔ lost count t := by
  rw [comparison]
  rcases t with ⟨⟨a,b⟩,⟨c,d⟩,_,z⟩
  change z = ⟨c,d⟩ at same
  subst z
  simp only [miss,missing,count,upwards,included] at *
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Distinguish endorsing a claim from allowing it to guide further inquiry. -/
structure Hearing where
  accepted : Pair
  guides : Pair
  fromAccepted : included guides accepted
def recording (g : Pair) : Hearing := ⟨both,g,by simp [included,both]⟩
def see (f : Hearing → Pair) (t : Trace Hearing) : Trace Pair :=
  ⟨f t.actual,f t.repaired,f t.clean,f t.due⟩

theorem further_inquiry :
    let t : Trace Hearing :=
      ⟨recording detail,recording both,recording both,recording both⟩
    ¬miss (see Hearing.accepted t) ∧ miss (see Hearing.guides t) ∧
    lost count (see Hearing.guides t) := by
  simp [see,recording,miss,missing,detail,both,comparison,count]

/-- Read each Boolean grade separately so a repair does not receive
credit for restoring the wrong contribution. -/
theorem split_reports (t : Trace Pair) :
    miss t ↔ lost (fun x => x.routine.toNat) t ∨ lost (fun x => x.correction.toNat) t := by
  have h (a b c : Bool) : (c ∧ b ∧ ¬a) ↔ a.toNat < c.toNat ∧ a.toNat < b.toNat := by
    cases a <;> cases b <;> cases c <;> decide
  simp only [comparison,miss,missing,h]

/-- Separate the ability to consult, an intentional veto, and prior trust. -/
def inviteUnder (available veto : Bool) (trust : Nat) :=
  invite (available && !veto) trust

theorem identical_silence :
    let low : Episode := ⟨1,2,2,2⟩
    let high : Episode := ⟨2,2,2,2⟩
    inviteUnder true false low.actual = inviteUnder true true high.actual ∧
    inviteUnder true false low.actual = inviteUnder false false high.actual ∧
    inviteUnder true false low.repaired = heard 2 ∧
    inviteUnder true true high.repaired = absent ∧
    inviteUnder false false high.repaired = absent ∧
    inviteUnder true false high.actual = heard 2 ∧
    Withheld degree low ∧ ¬Withheld degree high := by
  simp [inviteUnder,invite,(recognition_iff degree).mpr full_standing,Deficit,LocalDrop]

end Boundary

/-!
## Related arguments

When can an observer tell which accepted speaker lost credit through prejudice?
-/

namespace Exchange
open Reconstruction

-- Focus on accepted reports given grade two. Evidence may warrant three.
-- A separate field records credit for an otherwise matched comparison.
structure Row where
  warranted : Bool
  restored : Bool
  comparison : Bool
  deriving DecidableEq

def grade (b : Bool) := 2 + b.toNat
def episode (s : Row) : Episode :=
  ⟨2,grade s.restored,grade s.warranted,grade s.warranted⟩
def lost (s : Row) := s.warranted && s.restored
def hit (d r : Bool) := (d && r).toNat

theorem translate (s : Row) :
    degree (episode s).actual 2 ∧ degree (episode s).repaired 2 ∧
    (Withheld degree (episode s) ↔ lost s = true) := by
  rw [(recognition_iff degree).2 full_standing]
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> simp [lost,Deficit,LocalDrop,episode,grade,degree]

theorem accuse (s : Row) (G W : Episode → Prop) (identity : G (episode s))
    (respect : Respect degree G W) (h : lost s = true) : W (episode s) := by
  obtain ⟨d,r⟩ := ((recognition_iff degree).2 full_standing _).1 ((translate s).2.2.mpr h)
  exact central_case degree G W respect full_standing.1 full_standing.2 _ identity d r

-- Two otherwise equivalent records can differ in credit because the
-- comparison receives excess, or because the comparison is no repair.
def deficit : Row := ⟨true,true,true⟩
def surplus : Row := ⟨false,true,true⟩
def unrelated : Row := ⟨true,false,true⟩

theorem contrast :
    deficit.comparison = surplus.comparison ∧ deficit.comparison = unrelated.comparison ∧
    deficit.restored = surplus.restored ∧ deficit.warranted = unrelated.warranted ∧
    Withheld degree (episode deficit) ∧ ¬ Withheld degree (episode surplus) ∧
    ¬ Withheld degree (episode unrelated) := by
  simp only [(translate _).2.2]
  decide

def count : List Bool → Nat
  | [] => 0
  | d :: ds => d.toNat + count ds

-- Keep the order and warrant of every report. Record only how many
-- repairs reach three. The possible numbers of warranted losses can vary.
inductive Fits : List Bool → Nat → Nat → Prop
  | empty : Fits [] 0 0
  | next {ds : List Bool} {n k : Nat} (d r : Bool) (t : Fits ds n k) :
      Fits (d::ds) (r.toNat+n) (hit d r+k)

theorem size (ds : List Bool) : count ds ≤ ds.length := by
  induction ds with
  | nil => simp [count]
  | cons d _ ih => cases d <;> simp [count] <;> omega

theorem range {ds : List Bool} {r k : Nat} (h : Fits ds r k) :
    k ≤ count ds ∧ k ≤ r ∧ count ds + r ≤ ds.length + k := by
  induction h with
  | empty => simp [count]
  | next d back t ih =>
    cases d <;> cases back <;> simp [count,hit] <;> omega

theorem feasible (ds : List Bool) (r k : Nat)
    (low : count ds + r ≤ ds.length + k)
    (due : k ≤ count ds) (rep : k ≤ r) : Fits ds r k := by
  induction ds generalizing r k with
  | nil =>
    simp [count] at due low
    have h : r = 0 := by omega
    subst r k
    exact .empty
  | cons d ds ih =>
    have cap := size ds
    cases d
    · simp [count] at low due
      by_cases h : k = r
      · simpa [hit] using Fits.next false false (ih r k (by omega) due rep)
      rcases r with _|r
      · omega
      simpa [hit,Nat.add_comm] using Fits.next false true (ih r k (by omega) due (by omega))
    simp [count] at low due
    rcases k with _|k
    · simpa [hit] using Fits.next true false (ih r 0 (by omega) (by omega) (by omega))
    rcases r with _|r
    · omega
    simpa [hit,Nat.add_comm] using Fits.next true true (ih r k (by omega) (by omega) (by omega))

theorem interval (ds : List Bool) (r k : Nat) :
    Fits ds r k ↔ count ds + r - ds.length ≤ k ∧ k ≤ min (count ds) r := by
  constructor
  · intro h
    have := range h
    omega
  intro h
  exact feasible ds r k (by omega) (by omega) (by omega)

def dueList (l : List Row) := l.map Row.warranted
def backList (l : List Row) := l.map Row.restored
def total (l : List Row) := count (l.map lost)

theorem count_rows (xs : List Row) : Fits (dueList xs) (count (backList xs)) (total xs) := by
  induction xs with
  | nil => exact .empty
  | cons s _ ih => exact .next s.warranted s.restored ih

theorem realize {ds : List Bool} {r k : Nat} (h : Fits ds r k) :
    ∃ xs : List Row, dueList xs = ds ∧ count (backList xs) = r ∧ total xs = k := by
  induction h with
  | empty => exact ⟨[],rfl,rfl,rfl⟩
  | next d b h ih =>
    obtain ⟨xs,h1,h2,h3⟩ := ih
    exact ⟨⟨d,b,true⟩::xs,congrArg (List.cons d) h1,congrArg (b.toNat + ·) h2,
      congrArg (hit d b + ·) h3⟩

theorem any_rate (ds : List Bool) (r : Nat) (cap : r ≤ ds.length) :
    ∃ xs, dueList xs = ds ∧ count (backList xs) = r := by
  have h := size ds
  obtain ⟨xs,a,b,_⟩ := realize (feasible ds r (min (count ds) r) (by omega) (by omega) (by omega))
  exact ⟨xs,a,b⟩

theorem some_loss (ds : List Bool) (r : Nat) (_cap : r ≤ ds.length) :
    (∀ xs, dueList xs = ds → count (backList xs) = r → 0 < total xs) ↔
    ds.length < count ds + r := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro no
    obtain ⟨xs,a,b,c⟩ := realize (feasible ds r 0 (by omega) (by omega) (by omega))
    exact (Nat.ne_of_gt (h xs a b)) c
  intro h xs a b
  have t := range (count_rows xs)
  rw [a,b] at t
  omega

-- The named speaker is placed first and the remaining warrants retain their order.
def forced (d : Bool) (ds : List Bool) (r : Nat) : Prop :=
  ∀ s xs, dueList (s::xs) = d::ds → count (backList (s::xs)) = r →
    Withheld degree (episode s)

theorem who (d : Bool) (ds : List Bool) (r : Nat) (cap : r ≤ ds.length + 1) :
    forced d ds r ↔ d = true ∧ r = ds.length + 1 := by
  constructor
  · intro h
    obtain ⟨ys,a,b⟩ := any_rate (d::ds) r cap
    cases ys with
    | nil => cases a
    | cons s xs =>
      have t := (translate s).2.2.mp (h s xs a b)
      simp [dueList] at a
      simp [lost] at t
      refine ⟨a.1 ▸ t.1,?_⟩
      by_cases ht : r ≤ ds.length
      · obtain ⟨zs,h1,h2⟩ := any_rate ds r ht
        have w := (translate _).2.2.mp (h ⟨d,false,true⟩ zs (congrArg (List.cons d) h1)
            (by simpa [count,backList] using h2))
        simp [lost] at w
      omega
  rintro ⟨rfl,rfl⟩ s xs a b
  have u := size (backList xs)
  simp [backList] at u
  simp [dueList] at a
  have len := congrArg List.length a.2
  simp at len
  rw [(translate s).2.2]
  simp [lost,a.1]
  cases eq : s.restored
  · simp [backList,count,eq] at b
    omega
  rfl

def allGood : List Row := [deficit,deficit,⟨false,false,true⟩]
def one : List Row := [deficit,unrelated,surplus]
def other : List Row := [unrelated,deficit,surplus]
def none : List Row := [unrelated,unrelated,surplus]

theorem mixed :
    dueList allGood = dueList one ∧ dueList one = dueList other ∧
    count (backList allGood) = 2 ∧ count (backList one) = 2 ∧ count (backList other) = 2 ∧
    total allGood = 2 ∧ total one = 1 ∧ total other = 1 ∧
    total none = 0 ∧ count (backList none) = 1 ∧
    ¬ forced true [true,false] 2 ∧ forced true [true,false] 3 := by
  rw [who _ _ _ (by decide),who _ _ _ (by decide)]
  decide

-- In this second audit every listed speaker warrants the high grade.
abbrev Grant := Bool × Bool
def link (s : Grant) : Episode := ⟨grade s.1,grade s.2,3,3⟩
def recover (s : Grant) := !s.1 && s.2
def keep (s : Grant) := s.1 → s.2
def prior (xs : List Grant) := count (xs.map Prod.fst)
def post (xs : List Grant) := count (xs.map Prod.snd)
def gains (xs : List Grant) := count (xs.map recover)

theorem honest (s : Grant) : Withheld degree (link s) ↔ recover s = true := by
  rw [(recognition_iff degree).2 full_standing]
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> simp [link,grade,Deficit,LocalDrop,recover]

theorem balance (xs : List Grant) :
    post xs ≤ prior xs + gains xs ∧
    (post xs = prior xs + gains xs ↔ ∀ s ∈ xs, keep s) := by
  induction xs with
  | nil => simp [prior,post,gains,count]
  | cons s xs ih =>
    rcases s with ⟨a,b⟩
    have same : (∀ s ∈ (a,b)::xs, keep s) ↔ keep (a,b) ∧ (∀ s ∈ xs, keep s) := by simp
    rw [same, ← ih.2]
    have lo := ih.1
    cases a <;> cases b <;> simp [prior,post,gains,keep,recover,count] at lo ⊢ <;> omega

theorem counterflow :
    ∃ xs ys, prior xs = prior ys ∧ post xs = post ys ∧
    gains xs = 1 ∧ gains ys = 0 ∧ xs.map Prod.fst = ys.map Prod.fst := by
  exact ⟨[(false,true),(true,false)],[(false,false),(true,true)],by decide⟩

def pairA : List Grant := [(false,true),(false,false),(true,true)]
def pairB : List Grant := [(false,false),(false,true),(true,true)]

theorem same_totals :
    prior pairA = 1 ∧ prior pairB = 1 ∧ post pairA = 2 ∧ post pairB = 2 ∧
    pairA.map Prod.fst = pairB.map Prod.fst ∧
    (∀ s ∈ pairA, keep s) ∧ (∀ s ∈ pairB, keep s) ∧
    Withheld degree (link (false,true)) ∧ ¬ Withheld degree (link (false,false)) := by
  rw [honest,honest]
  simp [pairA,pairB,keep,recover]
  decide

theorem unique_candidate (b : Bool) (xs : List Grant) (already : ∀ s ∈ xs, s.1 = true)
    (higher : prior ((false,b)::xs) < post ((false,b)::xs)) :
    Withheld degree (link (false,b)) := by
  have noMore : post xs ≤ prior xs := by
    clear higher
    induction xs with
    | nil => exact Nat.le_refl _
    | cons s xs ih =>
      have hs := already s (by simp)
      have h := ih (fun t ht => already t (List.mem_cons_of_mem _ ht))
      simp [prior,post,count,hs] at *
      cases s.2 <;> simp <;> omega
  rw [honest]
  cases b
  · simp [prior,post,count] at higher noMore
    omega
  rfl

theorem ethical_return (b : Bool) (xs : List Grant) (already : ∀ s ∈ xs, s.1 = true)
    (higher : prior ((false,b)::xs) < post ((false,b)::xs))
    (G W : Episode → Prop) (id : G (link (false,b))) (h : Respect degree G W) :
    W (link (false,b)) := by
  obtain ⟨t,d,r,a⟩ := unique_candidate b xs already higher
  exact h _ t id d a r

theorem limits :
    Withheld degree (link (false,true)) ∧
    (¬ Respect degree (fun _ => True) (fun _ => False)) ∧
    Respect degree (fun _ => False) (fun _ => False) := by
  have w := (honest (false,true)).mpr rfl
  obtain ⟨t,d,r,a⟩ := w
  exact ⟨⟨t,d,r,a⟩,fun h => h _ t trivial d a r,fun _ _ bad => bad.elim⟩

def observed (xs : List Row) := xs.map Row.comparison
def matched (xs : List Row) := ∀ s ∈ xs, s.restored = s.comparison

theorem convert (xs : List Row) (m : matched xs) :
    (backList xs = observed xs) ∧
    (∀ s ∈ xs, Withheld degree (episode s) ↔
      s.warranted = true ∧ s.comparison = true) := by
  constructor
  · exact List.map_congr_left (fun s h => m s h)
  intro s h
  rw [(translate s).2.2]
  simp [lost,m s h]

theorem repeated (n : Nat) :
    observed (List.replicate n deficit) = observed (List.replicate n unrelated) ∧
    dueList (List.replicate n deficit) = dueList (List.replicate n unrelated) ∧
    total (List.replicate n deficit) = n ∧ total (List.replicate n unrelated) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ,observed,dueList,total,List.map_cons,count] at *
    exact ⟨congrArg (List.cons true) ih.1,congrArg (List.cons true) ih.2.1,
      by change 1 + _ = _; rw [ih.2.2.1,Nat.add_comm],
      by change 0 + _ = _; rw [ih.2.2.2]⟩
end Exchange

end Philosophy.Arguments.TestimonialInjustice
end
