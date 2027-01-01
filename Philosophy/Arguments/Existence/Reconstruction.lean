module

public import Std

/-!
# Kant — Existence and the ontological proof

Can necessary existence distinguish two individuals in the same world, and how does that bear
on Scott’s fifth axiom?
-/

@[expose] public section
namespace Philosophy.Arguments.Existence

/-!
Kant's test of determination and Scott's necessary existence.
The opening definitions and four supporting lemmas are reproduced from
Study 01, ScottKB, with only the surrounding namespace and comments changed.
The new comparison begins at "Positing an instance".
-/
namespace Reconstruction

abbrev Access (W : Type) := W → W → Prop
abbrev Sentence (W : Type) := W → Prop
abbrev Property (W I : Type) := I → Sentence W
abbrev Positive (W I : Type) := Property W I → Sentence W

variable {W I : Type} {R : Access W} {P : Positive W I}

def valid (f : Sentence W) : Prop := ∀ w, f w
def box (r : Access W) (f : Sentence W) : Sentence W :=
  fun w => ∀ v, r w v → f v
def dia (r : Access W) (f : Sentence W) : Sentence W :=
  fun w => ∃ v, r w v ∧ f v
def ex (p : Property W I) : Sentence W := fun w => ∃ x, p x w
def neg (p : Property W I) : Property W I := fun x w => ¬ p x w
def entails (r : Access W) (p q : Property W I) : Sentence W :=
  box r (fun v => ∀ x, p x v → q x v)
def B (r : Access W) : Prop := ∀ w v, r w v → r v w

-- D1, D2 and D3. In D2 Scott requires actual possession.
def G (pos : Positive W I) : Property W I :=
  fun x w => ∀ p, pos p w → p x w
def ess (r : Access W) (p : Property W I) : Property W I :=
  fun x w => p x w ∧ ∀ q, q x w → entails r p q w
def NE (r : Access W) : Property W I :=
  fun x w => ∀ p, ess r p x w → box r (ex p) w

-- These propositions are global. In particular A2 is evaluated at the
-- world where the positivity premise holds, with necessity relative to it.
def A1a (pos : Positive W I) : Prop := ∀ p w, pos (neg p) w → ¬ pos p w
def A1b (pos : Positive W I) : Prop := ∀ p w, ¬ pos p w → pos (neg p) w
def A2 (r : Access W) (pos : Positive W I) : Prop :=
  ∀ p q w, pos p w → entails r p q w → pos q w
def A3 (pos : Positive W I) : Prop := valid (pos (G pos))
def A4 (r : Access W) (pos : Positive W I) : Prop :=
  ∀ p w, pos p w → box r (pos p) w
def A5 (r : Access W) (pos : Positive W I) : Prop := valid (pos (NE r))

structure Scott (r : Access W) (pos : Positive W I) : Prop where
  a1a : A1a pos
  a1b : A1b pos
  a2 : A2 r pos
  a3 : A3 pos
  a4 : A4 r pos
  a5 : A5 r pos

theorem t1 (a1a : A1a P) (a2 : A2 R P) (p : Property W I) (w : W)
    (hp : P p w) : dia R (ex p) w := by
  apply Classical.byContradiction
  intro impossible
  have entail : entails R p (neg p) w := by
    intro v edge y h
    exact fun _ => impossible ⟨v, edge, y, h⟩
  exact a1a p w (a2 p (neg p) w hp entail) hp

def point (x : I) (w : W) : Property W I := fun y v => x = y ∧ w = v

theorem point_essence (r : Access W) (x : I) (w : W) : ess r (point x w) x w := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro q qx v _ y atPoint
  obtain ⟨rfl, rfl⟩ := atPoint
  exact qx

theorem ne_iff (r : Access W) (x : I) (w : W) :
    NE r x w ↔ ∀ v, r w v → w = v := by
  constructor
  · intro ne v edge
    obtain ⟨_, h⟩ := ne (point x w) (point_essence r x w) v edge
    exact h.2
  · intro same p hp v edge
    cases same v edge
    exact ⟨x, hp.1⟩

def Diagonal (r : Access W) : Prop := ∀ w v, r w v ↔ w = v

-- t1 at NE supplies a successor v. By symmetry w is a successor of v.
-- Thus v = w. Now NE at w forces every edge out of w to be its self-loop.
theorem diagonal (a1a : A1a P) (a2 : A2 R P) (a5 : A5 R P) (sym : B R) :
    Diagonal R := by
  intro w v
  obtain ⟨u, edge, x, ne⟩ := t1 a1a a2 (NE R) w (a5 w)
  have same := (ne_iff R x u).mp ne
  have hw : u = w := same w (sym w u edge)
  subst u
  exact ⟨same v, fun h => h ▸ edge⟩

/-! Positing an instance. A candidate is available for description even
where it fails to be present. No existence follows from the type. -/
def instantiated (present : Property W I) (description : I → Prop) (w : W) : Prop :=
  ∃ x, description x ∧ present x w

def FromDescription (present : Property W I) : Prop :=
  ∃ answer : (I → Prop) → Prop, ∀ d w, answer d ↔ instantiated present d w

/-- With unrestricted descriptions, answering every existential question
from a description alone is possible exactly for fixed populations. -/
theorem description_iff (e : Property W I) :
    FromDescription e ↔ ∀ x w v, e x w → e x v := by
  constructor
  · rintro ⟨answer, correct⟩ x w v hx
    have yes := (correct (fun y => y = x) w).mpr ⟨x, rfl, hx⟩
    obtain ⟨y, hy, present⟩ := (correct (fun y => y = x) v).mp yes
    exact hy ▸ present
  · intro stable
    refine ⟨fun d => ∃ u, instantiated e d u, fun d w => ⟨?_, fun h => ⟨w, h⟩⟩⟩
    rintro ⟨v, x, hd, hx⟩
    exact ⟨x, hd, stable x v w hx⟩

/-- Removing all instances allows even opposed conditional predications. -/
theorem cancellation (e : Property W I) (d : I → Prop) (w : W) :
    ¬ instantiated e d w ↔
    ∀ q : I → Prop, ∀ x, d x → e x w → q x := by
  constructor
  · exact fun none _ x hx present => False.elim (none ⟨x, hx, present⟩)
  · rintro h ⟨x, hx, present⟩
    exact h (fun _ => False) x hx present

/-! Proposed test of contribution at a fixed world. Does a predicate
separate candidates there? This is a test, not Kant's own definition. -/
def SortsAt (p : Property W I) (w : W) : Prop :=
  ∃ x y, p x w ∧ ¬ p y w

theorem no_sorting (r : Access W) (w : W) :
    ¬ SortsAt (NE r : Property W I) w := by
  rintro ⟨x, y, hx, hy⟩
  exact hy ((ne_iff r y w).mpr ((ne_iff r x w).mp hx))

theorem local_dilemma (r : Access W) (w : W)
    (test : P (NE r) w → SortsAt (NE r : Property W I) w) : ¬ P (NE r) w :=
  fun hp => no_sorting r w (test hp)

/-- Applied generally the test already fails for the universal
property, without mentioning NE or A5. -/
theorem too_strong (a2 : A2 R P) (a3 : A3 P) (w : W) :
    ¬ (∀ p, P p w → SortsAt p w) := by
  intro test
  let top : Property W I := fun _ _ => True
  have pos := a2 (G P) top w (a3 w) (fun _ _ _ _ => True.intro)
  obtain ⟨_, _, _, no⟩ := test top pos
  exact no True.intro

/-- Allow positive properties which apply to everyone here. -/
def WithUniversalException (pos : Positive W I) : Prop :=
  ∀ p w, pos p w → SortsAt p w ∨ ∀ x, p x w

def LocalWitness (pos : Positive W I) : Prop :=
  ∀ p w, pos p w → ex p w

theorem exception_iff (inhabitant : I) :
    WithUniversalException P ↔ LocalWitness P := by
  constructor
  · intro allow p w hp
    rcases allow p w hp with ⟨x, _, yes, _⟩ | all
    · exact ⟨x, yes⟩
    · exact ⟨inhabitant, all inhabitant⟩
  · intro instances p w hp
    obtain ⟨x, hx⟩ := instances p w hp
    by_cases except : ∃ y, ¬ p y w
    · obtain ⟨y, hy⟩ := except
      exact .inl ⟨x, y, hx, hy⟩
    · exact .inr (fun y => Classical.byContradiction fun h => except ⟨y, h⟩)

/-- Positivity at w of "being at w" is forced by a local G witness
and A1b. Transport it by A4 and require an instance at the destination. -/
theorem local_restricts (a1b : A1b P) (a3 : A3 P) (a4 : A4 R P)
    (loc : LocalWitness P) (w v : W) (edge : R w v) : w = v := by
  obtain ⟨x, gx⟩ := loc (G P) w (a3 w)
  let here : Property W I := fun _ u => w = u
  have pos : P here w :=
    Classical.byContradiction fun h => gx (neg here) (a1b here w h) rfl
  obtain ⟨_, same⟩ := loc here v (a4 here w pos v edge)
  exact same

/-- Under the remaining Scott axioms and symmetry the relaxed test has
precisely the strength of A5. No premise here states A5. -/
theorem bridge_iff_a5 (inhabitant : I) (a1a : A1a P) (a1b : A1b P) (a2 : A2 R P)
    (a3 : A3 P) (a4 : A4 R P) (sym : B R) :
    WithUniversalException P ↔ A5 R P := by
  rw [exception_iff inhabitant]
  constructor
  · intro loc w
    exact a2 (G P) (NE R) w (a3 w) (fun v _ x _ =>
      (ne_iff R x v).mpr (local_restricts a1b a3 a4 loc v))
  · intro a5 p w pos
    obtain ⟨v, edge, instanceAtV⟩ := t1 a1a a2 p w pos
    have same := (diagonal a1a a2 a5 sym w v).mp edge
    subst v
    exact instanceAtV

/-! Counterchecks. Each natural number describes a possible purse
by its balance. Both ledgers include a one-thaler purse. -/
def purse : Property Bool Nat := fun n w => n = 1 ∨ (w = true ∧ n = 100)
def hundred (n : Nat) : Prop := n = 100
def herePositive : Positive Bool Nat := fun p w => p 1 w

theorem thalers :
    (∀ w, ∃ n, purse n w) ∧
    instantiated purse hundred true ∧ ¬ instantiated purse hundred false ∧
    ¬ FromDescription purse ∧
    Scott Eq herePositive ∧ B (@Eq Bool) ∧
    (∀ w, ¬ SortsAt (NE Eq : Property Bool Nat) w) := by
  have empty : ¬ instantiated purse hundred false := by
    rintro ⟨n, hn, h⟩
    change n = 100 at hn
    subst n
    exact h.elim (by decide : 100 ≠ 1) (fun impossible => Bool.false_ne_true impossible.1)
  refine ⟨fun _ => ⟨1, .inl rfl⟩, ⟨100, rfl, .inr ⟨rfl, rfl⟩⟩, empty,
    fun h => empty ⟨100, rfl, (description_iff purse).mp h 100 true false (.inr ⟨rfl, rfl⟩)⟩,
    ⟨fun _ _ h => h, fun _ _ h => h, ?_, fun _ _ h => h, ?_, ?_⟩,
    fun _ _ h => h.symm, fun w => no_sorting Eq w⟩
  · exact fun _ _ w pos h => h w rfl 1 pos
  · intro p w h v e
    subst v
    exact h
  · exact fun w => (ne_iff Eq 1 w).mpr fun _ h => h

def every : Access Bool := fun _ _ => True
def awayPositive : Positive Bool Nat := fun p _ => p 1 true

theorem without_a5 :
    A1a awayPositive ∧ A1b awayPositive ∧ A2 every awayPositive ∧
    A3 awayPositive ∧ A4 every awayPositive ∧ B every ∧ ¬ A5 every awayPositive ∧
    valid (dia every (ex (G awayPositive))) ∧ ¬ ex (G awayPositive) false ∧
    ¬ WithUniversalException awayPositive ∧ ¬ FromDescription purse := by
  have missing : ¬ ex (G awayPositive) false := by
    rintro ⟨_, g⟩
    exact Bool.false_ne_true (g (fun _ w => w = true) rfl)
  have a3 : A3 awayPositive := fun _ _ h => h
  exact ⟨fun _ _ h => h, fun _ _ h => h,
    fun _ _ _ h he => he true True.intro 1 h, a3, fun _ _ h _ _ => h,
    fun _ _ _ => True.intro,
    fun h => (Ne.symm Bool.false_ne_true) ((ne_iff every 1 true).mp (h true) false True.intro),
    fun _ => ⟨true, True.intro, 1, fun _ h => h⟩, missing,
    fun h => missing ((exception_iff 1).mp h _ false (a3 false)), thalers.2.2.2.1⟩

/-! Rival semantics. Keep Scott's two clauses for essence but let all
admissible predicates depend only on a signature. -/
variable {F : Type}

def profileEss (r : Access W) (key : I → W → F) (p : F → Prop) (x : I) (w : W) :=
  p (key x w) ∧ ∀ q : F → Prop, q (key x w) →
    ∀ v, r w v → ∀ y, p (key y v) → q (key y v)

def profileNE (r : Access W) (key : I → W → F) : Property W I :=
  fun x w => ∀ p, profileEss r key p x w → ∀ v, r w v → ∃ y, p (key y v)

theorem recurrence_iff (r : Access W) (key : I → W → F) (x : I) (w : W) :
    profileNE r key x w ↔ ∀ v, r w v → ∃ y, key y v = key x w := by
  constructor
  · intro h
    apply h (fun t => t = key x w)
    exact ⟨rfl, fun q hq _ _ _ same => Eq.mpr (congrArg q same) hq⟩
  · intro recur p essHere v edge
    obtain ⟨y, same⟩ := recur v edge
    exact ⟨y, Eq.mpr (congrArg p same) essHere.1⟩

theorem full_key (r : Access W) (x : I) (w : W) :
    profileNE r (fun y v => (y, v)) x w ↔ NE r x w := by
  rw [recurrence_iff, ne_iff]
  exact ⟨fun h v e => (h v e).elim (fun _ eq => (congrArg Prod.snd eq).symm),
         fun h v e => ⟨x, congrArg (fun u => (x, u)) (h v e).symm⟩⟩

/-- At the first world the two candidates have different signatures.
At the second only the first signature survives, on both candidates. -/
def quality (x w : Bool) : Bool := x && !w

theorem restricted_contrast :
    SortsAt (profileNE every quality) false ∧
    ¬ SortsAt (NE every : Property Bool Bool) false := by
  refine ⟨⟨false, true, ?_, ?_⟩, no_sorting every false⟩
  · exact (recurrence_iff every quality false false).mpr fun _ _ => ⟨false, rfl⟩
  · intro h
    obtain ⟨x, hx⟩ := (recurrence_iff every quality true false).mp h true True.intro
    cases x <;> cases hx

/-! What if a reader also requires the witness to appear on a ledger?
The ledger is an extra predicate. Scott's quantifiers, the definition
of God-likeness and the definition of necessary existence stay fixed. -/

def positedG (pos : Positive W I) (present : Property W I) : Sentence W :=
  fun w => instantiated present (fun x => G pos x w) w

/-- An instance of G need not appear on a specified ledger. With A1b,
having such an instance on the ledger amounts to two separate claims. -/
theorem ledger_answer (a1b : A1b P) (present : Property W I) (w : W) :
    positedG P present w ↔ ex (G P) w ∧ P present w := by
  constructor
  · rintro ⟨x, gx, listed⟩
    refine ⟨⟨x, gx⟩, ?_⟩
    exact Classical.byContradiction fun absent => gx (neg present) (a1b present w absent) listed
  · rintro ⟨⟨x, gx⟩, pos⟩
    exact ⟨x, gx, gx present pos⟩

/-- Under the other axioms, A5 is equivalent to this uniform rule for
answering ledger questions. It does not say which ledgers are positive. -/
theorem ledger_rule_iff_a5 (inhabitant : I) (a1a : A1a P) (a1b : A1b P)
    (a2 : A2 R P) (a3 : A3 P) (a4 : A4 R P) (sym : B R) :
    (∀ present w, positedG P present w ↔ P present w) ↔ A5 R P := by
  rw [← bridge_iff_a5 inhabitant a1a a1b a2 a3 a4 sym, exception_iff inhabitant]
  constructor
  · intro rule p w pos
    obtain ⟨x, _, yes⟩ := (rule p w).mpr pos
    exact ⟨x, yes⟩
  · intro witnesses present w
    exact (ledger_answer a1b present w).trans (and_iff_right (witnesses _ w (a3 w)))

def onlyBalance (n : Nat) : Property Bool Nat := fun x _ => x = n

/-- Same Scott model, same world, two nonempty choices for the extra
ledger. Ordinary exemplification of G stays true in both readings. -/
theorem ledger_contrast :
    Scott Eq herePositive ∧ B (@Eq Bool) ∧
    ∀ w, ex (onlyBalance 1) w ∧ ex (onlyBalance 100) w ∧ ex (G herePositive) w ∧
      positedG herePositive (onlyBalance 1) w ∧ ¬ positedG herePositive (onlyBalance 100) w := by
  obtain ⟨_, _, _, _, sc, sym, _⟩ := thalers
  have rule := (ledger_rule_iff_a5 1 sc.a1a sc.a1b sc.a2 sc.a3 sc.a4 sym).mpr sc.a5
  refine ⟨sc, sym, fun w => ⟨⟨1, rfl⟩, ⟨100, rfl⟩, ⟨1, fun _ h => h⟩, ?_, ?_⟩⟩
  · exact (rule _ w).mpr rfl
  · exact fun h => (by decide : (1 : Nat) ≠ 100) ((rule _ w).mp h)

end Reconstruction

end Philosophy.Arguments.Existence
end
