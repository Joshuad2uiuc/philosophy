module

public import Philosophy.Logic.Bilateral.Examples

/-!
# One language for partial truth and revision

The bodies of named sentences use classical facts and truth ascriptions
to other names, including their own. Kripke's Strong Kleene jump starts
with no truth or falsity information. Consistency excludes the fourth
bilateral value. A classical revision instead starts with an arbitrary
two-valued hypothesis and reevaluates every body simultaneously.

See Kripke (1975), pp. 703–709, and Kremer and Rivello, SEP *The Revision
Theory of Truth*, §§3.1–3.2 and 4.5, on Gupta and Belnap's approach.
The index set supplies reference directly. There are no quantifiers,
codes or general transfinite construction here.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Truth
open Philosophy.Logic.Bilateral

variable {I : Type}

/-- A left atom is an interpreted ground fact. A right atom asks
whether the sentence with the indicated name is true. -/
abbrev System (I : Type) := I → Formula (Sum Bool I)

def ground (b : Bool) : Formula (Sum Bool I) := .atom (.inl b)
def says (i : I) : Formula (Sum Bool I) := .atom (.inr i)

def jump (d : System I) (v : I → Evidence) (i : I) : Evidence :=
  eval (Sum.elim Evidence.ofBool v) (d i)

def revise (d : System I) (h : I → Bool) (i : I) : Bool :=
  boolean (Sum.elim id h) (d i)

def stage (d : System I) : Nat → I → Evidence
  | 0 => fun _ => .gap
  | n+1 => jump d (stage d n)

def run (d : System I) (h : I → Bool) : Nat → I → Bool
  | 0 => h
  | n+1 => revise d (run d h n)

/-- Persistent on the tail of this sequence of finite revisions. -/
def Settles (d : System I) (h : I → Bool) (i : I) (b : Bool) : Prop :=
  ∃ n, ∀ m, n ≤ m → run d h m i = b

def Fixed (d : System I) (v : I → Evidence) : Prop :=
  (∀ i, (v i).Consistent) ∧ jump d v = v

def Least (d : System I) (v : I → Evidence) : Prop :=
  Fixed d v ∧ ∀ w, Fixed d w → ∀ i, (v i).Below (w i)

variable {d : System I} {v w : I → Evidence}

theorem jump_mono (sub : ∀ i, (v i).Below (w i)) (i : I) :
    (jump d v i).Below (jump d w i) := by
  apply eval_mono
  rintro (b|j)
  · exact ⟨id,id⟩
  exact sub j

theorem gap_below (e : Evidence) : Evidence.gap.Below e :=
  ⟨fun h => (Bool.false_ne_true h).elim,fun h => (Bool.false_ne_true h).elim⟩

theorem stage_growth (d : System I) (n : Nat) (i : I) :
    (stage d n i).Below (stage d (n+1) i) := by
  induction n generalizing i with
  | zero => exact gap_below _
  | succ n ih => exact jump_mono (d := d) ih i

/-- The classical step agrees with the partial step on total hypotheses. -/
theorem jump_total (d : System I) (h : I → Bool) (i : I) :
    jump d (Evidence.ofBool ∘ h) i = Evidence.ofBool (revise d h i) := by
  have same : Sum.elim Evidence.ofBool (Evidence.ofBool ∘ h) =
      Evidence.ofBool ∘ Sum.elim id h := by
    funext a
    cases a <;> rfl
  unfold jump revise
  rw [same,eval_of_bool]

theorem stage_below_fixed (f : Fixed d v) (n : Nat) (i : I) :
    (stage d n i).Below (v i) := by
  induction n generalizing i with
  | zero => exact gap_below _
  | succ n ih =>
    have k := jump_mono (d := d) ih i
    rw [f.2] at k
    exact k

/-- Start classical revision anywhere, even several steps earlier.
Its verdicts extend all information reached from the empty assignment. -/
theorem stage_below_run (d : System I) (h : I → Bool) (n m : Nat) (le : n ≤ m) (i : I) :
    (stage d n i).Below (Evidence.ofBool (run d h m i)) := by
  induction n generalizing m i with
  | zero => exact gap_below _
  | succ n ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero n le).elim
    | succ m =>
      have before : ∀ j, (stage d n j).Below ((Evidence.ofBool ∘ run d h m) j) :=
        ih m (Nat.le_of_succ_le_succ le)
      have k := jump_mono (d := d) before i
      rw [jump_total] at k
      exact k

theorem stages_consistent (d : System I) (n : Nat) (i : I) :
    (stage d n i).Consistent := by
  have k := stage_below_run d (fun _ => false) n n (Nat.le_refl _) i
  rintro ⟨a,b⟩
  exact ((bivalent_iff _).mp (show Bivalent (Evidence.ofBool (run d (fun _ => false) n i))
    from rfl)).2 ⟨k.1 a,k.2 b⟩

theorem least_of_stop {n : Nat} (stop : stage d (n+1) = stage d n) :
    Least d (stage d n) :=
  ⟨⟨stages_consistent d n,stop⟩,fun _ f => stage_below_fixed f n⟩

/-- Any classical value reached from below at a finite stage eventually
persists in every classical revision sequence. The converse fails below. -/
theorem grounded_settles {n : Nat} {i : I} {b : Bool}
    (known : stage d n i = Evidence.ofBool b) (h : I → Bool) : Settles d h i b := by
  refine ⟨n,?_⟩
  intro m le
  have k := stage_below_run d h n m le i
  rw [known] at k
  cases b <;> cases e : run d h m i <;> simp [Evidence.Below,Evidence.ofBool,e] at *

/-- First limit stage in the Gupta and Belnap style. All eventual
verdicts must be kept. This is a constraint on possible hypotheses,
with no prescribed choice for oscillating sentences. -/
def AtOmega (d : System I) (h limit : I → Bool) : Prop :=
  ∀ i b, Settles d h i b → limit i = b

theorem settles_unique {h : I → Bool} {i : I} {a b : Bool}
    (ha : Settles d h i a) (hb : Settles d h i b) : a = b := by
  obtain ⟨n,k⟩ := ha
  obtain ⟨m,l⟩ := hb
  exact (k (n + m) (Nat.le_add_right n m)).symm.trans (l (n + m) (Nat.le_add_left m n))

namespace Sentences

inductive Name where | snow | liar | teller | report | excluded
open Name

/-- Snow is falling. The Liar denies its own truth. The Truth Teller
affirms its own truth. The report says either the snow claim or the
Liar is true. The final sentence applies excluded middle to the Liar. -/
def book (falling : Bool) : System Name
  | snow => ground falling
  | liar => (says liar).neg
  | teller => says teller
  | report => (says snow).disj (says liar)
  | excluded => (says liar).disj (says liar).neg

variable {falling : Bool} {x : Name → Evidence}

/-- The second approximation already gives a least fixed point. -/
theorem least (b : Bool) : Least (book b) (stage (book b) 2) := by
  apply least_of_stop
  funext i
  cases b <;> cases i <;> rfl

/-- The Liar is gappy at every consistent fixed point. The glut fixed
by negation in the larger bilateral space is unavailable here. -/
theorem liar_gap (f : Fixed (book falling) x) : x liar = .gap := by
  have e : x liar = (x liar).neg := (congrFun f.2 liar).symm
  apply ((neg_fixed_iff _).mp e).resolve_right
  intro g
  have k := f.1 liar
  rw [g] at k
  exact k ⟨rfl,rfl⟩

/-- Start with no information and the Truth Teller stays gappy.
There are also fixed points for every consistent choice of its value. -/
theorem teller_choices (b : Bool) :
    (∀ n, stage (book b) n teller = .gap) ∧
    ∀ e, e.Consistent → ∃ y, Fixed (book b) y ∧ y teller = e := by
  constructor
  · intro n
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  intro e clean
  let base := stage (book b) 2
  let y : Name → Evidence := Name.rec (motive := fun _ => Evidence)
    (base snow) (base liar) e (base report) (base excluded)
  refine ⟨y,⟨?_,?_⟩,rfl⟩
  · intro i
    cases i <;> first | exact clean | exact stages_consistent (book b) 2 _
  funext i
  cases b <;> cases i <;> rfl

/-- A true ground disjunct resolves the report in two steps. A false
one leaves its value tied to the Liar, even at other fixed points. -/
theorem weather :
    stage (book true) 1 report = .gap ∧
    stage (book true) 2 report = .trueOnly ∧
    (∀ h, Settles (book true) h report true) ∧
    (∀ y, Fixed (book false) y → y report = .gap) := by
  refine ⟨rfl,rfl,grounded_settles (n := 2) rfl,?_⟩
  intro y f
  have a : y snow = .falseOnly := (congrFun f.2 snow).symm
  have e : y report = (y snow).disj (y liar) := (congrFun f.2 report).symm
  rw [e,a,liar_gap f]
  rfl

/-- No starting hypothesis makes the Liar settle. Successive
finite revisions always disagree on its truth. -/
theorem liar_reverses (b : Bool) (h : Name → Bool) :
    (∀ n, run (book b) h (n+1) liar = !(run (book b) h n liar)) ∧
    ¬∃ value, Settles (book b) h liar value := by
  refine ⟨fun _ => rfl,?_⟩
  rintro ⟨value,n,k⟩
  have step : (!(run (book b) h n liar)) = value := k (n+1) (Nat.le_succ n)
  rw [k n (Nat.le_refl _)] at step
  cases value <;> contradiction

/-- Within each sequence the Truth Teller keeps its initial value.
Across sequences neither choice wins. -/
theorem teller_persists (b : Bool) :
    (∀ h n, run (book b) h n teller = h teller) ∧
    ¬∃ value, ∀ h, Settles (book b) h teller value := by
  have same (h : Name → Bool) (n : Nat) : run (book b) h n teller = h teller := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  refine ⟨same,?_⟩
  rintro ⟨value,k⟩
  obtain ⟨n,s⟩ := k (fun _ => !value)
  have e := s n (Nat.le_refl _)
  rw [same] at e
  cases value <;> contradiction

/-- Excluded middle about the Liar separates classical stability from
even having a value at some Strong Kleene fixed point. -/
theorem excluded_middle (b : Bool) :
    (∀ y, Fixed (book b) y → y excluded = .gap) ∧
    (∀ h, Settles (book b) h excluded true) ∧
    ¬∃ n, stage (book b) n excluded = .trueOnly := by
  have gap (y : Name → Evidence) (f : Fixed (book b) y) : y excluded = .gap := by
    have e : y excluded = (y liar).disj (y liar).neg := (congrFun f.2 excluded).symm
    rw [e,liar_gap f]
    rfl
  refine ⟨gap,?_,?_⟩
  · intro h
    refine ⟨1,?_⟩
    rintro (_|n) le
    · exact (Nat.not_succ_le_zero 0 le).elim
    change (run (book b) h n liar || !(run (book b) h n liar)) = true
    cases run (book b) h n liar <;> rfl
  rintro ⟨n,h⟩
  have k := stage_below_fixed (least b).1 n excluded
  rw [gap _ (least b).1,h] at k
  exact Bool.false_ne_true (k.1 rfl)

/-- With snow falling, the first limit fixes all four other entries.
The Liar is free at that limit, then reverses again one step later. -/
theorem first_limit (h : Name → Bool) :
    (∀ limit, AtOmega (book true) h limit →
      limit snow = true ∧ limit report = true ∧ limit excluded = true ∧
      limit teller = h teller) ∧
    ∀ b, ∃ limit, AtOmega (book true) h limit ∧ limit liar = b ∧
      revise (book true) limit liar = !b := by
  have s : Settles (book true) h snow true := grounded_settles (n := 1) rfl h
  have r := weather.2.2.1 h
  have x := (excluded_middle true).2.1 h
  have t : Settles (book true) h teller (h teller) :=
    ⟨0, fun n _ => (teller_persists true).1 h n⟩
  constructor
  · intro limit k
    exact ⟨k _ _ s,k _ _ r,k _ _ x,k _ _ t⟩
  intro b
  let limit : Name → Bool := Name.rec (motive := fun _ => Bool)
    true b (h teller) true true
  refine ⟨limit,?_,rfl,rfl⟩
  intro i val k
  cases i with
  | snow => exact settles_unique s k
  | report => exact settles_unique r k
  | excluded => exact settles_unique x k
  | teller => exact settles_unique t k
  | liar => exact ((liar_reverses true h).2 ⟨val,k⟩).elim

end Sentences

end Philosophy.Logic.Studies.Truth
end
