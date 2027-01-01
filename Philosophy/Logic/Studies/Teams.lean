module

public import Std

/-!
# Dependence and imperfect information

A row packages an assignment to a fixed tuple of variables. Projections may
select subtuples. We use the team clauses for functional dependence, lax
disjunction and existential extension by a fresh variable. See Pietro Galliani,
[Dependence Logic, §2](https://plato.stanford.edu/entries/logic-dependence/#TeamSema).

For a universal block followed by existential moves, each pure strategy
function receives the visible universal coordinates. This follows Tero
Tulenheimo, [Independence Friendly Logic, §3.2](https://plato.stanford.edu/entries/logic-if/#Sem).
The examples below concern only these prefixes. The player making the
existential moves cannot use an earlier answer as an additional signal.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Teams

variable {R K V : Type}

abbrev Team (R : Type) := R → Prop

/-- On this team, equal keys always give equal values. -/
def Depends (X : Team R) (key : R → K) (value : R → V) : Prop :=
  ∀ r s, X r → X s → key r = key s → value r = value s

/-- Disjunction permits overlapping subteams whose union is the input. -/
def Split (X : Team R) (P Q : Team R → Prop) : Prop :=
  ∃ Y Z, (∀ r, X r ↔ Y r ∨ Z r) ∧ P Y ∧ Q Z

def Constant (X : Team R) : Prop := Depends X (fun _ => ()) id

theorem Depends.restrict {X Y : Team R} {k : R → K} {v : R → V}
    (h : Depends X k v) (sub : ∀ r, Y r → X r) : Depends Y k v :=
  fun r s a b => h r s (sub _ a) (sub _ b)

/-- Merging two individually valid tables also requires checking across them. -/
theorem merge_iff {X Y : Team R} {k : R → K} {v : R → V}
    (hx : Depends X k v) (hy : Depends Y k v) :
    Depends (fun r => X r ∨ Y r) k v ↔
      ∀ r s, X r → Y s → k r = k s → v r = v s := by
  constructor
  · exact fun h r s a b => h r s (.inl a) (.inr b)
  · rintro h r s (a | a) (b | b) e
    · exact hx r s a b e
    · exact h r s a b e
    · exact (h s r b a e.symm).symm
    · exact hy r s a b e

-- The same course number is assigned different rooms on two schedules.
theorem schedule_conflict :
    let X : Team (Nat × Nat) := (· = (7, 101))
    let Y : Team (Nat × Nat) := (· = (7, 202))
    Depends X Prod.fst Prod.snd ∧ Depends Y Prod.fst Prod.snd ∧
      ¬Depends (fun r => X r ∨ Y r) Prod.fst Prod.snd := by
  dsimp
  have single (r : Nat × Nat) : Depends (· = r) Prod.fst Prod.snd := by
    rintro _ _ rfl rfl _
    rfl
  exact ⟨single _, single _, fun h =>
    (by decide : (101 : Nat) ≠ 202) (h (7,101) (7,202) (.inl rfl) (.inr rfl) rfl)⟩

-- On a single column, splitting into two constant teams admits exactly
-- the teams covered by two values. The split may use an empty side.
theorem two_constancies_iff [Nonempty R] (X : Team R) :
    Split X Constant Constant ↔ ∃ a b, ∀ r, X r → r = a ∨ r = b := by
  constructor
  · have bound (Y : Team R) (c : Constant Y) : ∃ a, ∀ r, Y r → r = a := by
      by_cases h : ∃ a, Y a
      · obtain ⟨a, ha⟩ := h
        exact ⟨a, fun r hr => c r a hr ha rfl⟩
      · obtain ⟨a⟩ := ‹Nonempty R›
        exact ⟨a, fun r hr => (h ⟨r,hr⟩).elim⟩
    rintro ⟨Y,Z,cov,hY,hZ⟩
    obtain ⟨a,left⟩ := bound Y hY
    obtain ⟨b,right⟩ := bound Z hZ
    exact ⟨a,b,fun r h => ((cov r).mp h).imp (left r) (right r)⟩
  · rintro ⟨a,b,h⟩
    refine ⟨fun r => X r ∧ r = a, fun r => X r ∧ r = b, ?_, ?_, ?_⟩
    · exact fun r => ⟨fun e => (h r e).imp (And.intro e) (And.intro e),
        fun e => e.elim And.left And.left⟩
    · exact fun _ _ x y _ => x.2.trans y.2.symm
    · exact fun _ _ x y _ => x.2.trans y.2.symm

theorem split_boundary :
    Split (fun n : Nat => n < 2) Constant Constant ∧
    ¬Constant (fun n : Nat => n < 2) ∧
    ¬Split (fun n : Nat => n < 3) Constant Constant := by
  refine ⟨(two_constancies_iff _).mpr ⟨0,1,fun _ _ => by omega⟩,?_,?_⟩
  · exact fun h => Nat.zero_ne_one (h 0 1 (by decide) (by decide) rfl)
  · intro h
    obtain ⟨a,b,f⟩ := (two_constancies_iff _).mp h
    have p := f 0 (by decide)
    have q := f 1 (by decide)
    have r := f 2 (by decide)
    omega

/-- A fresh column ranges over a nonempty set of answers for each initial row. -/
def Supply (X : Team R) (test : R → V → Prop) (key : R → K) : Prop :=
  ∃ Y : Team (R × V), (∀ r, X r ↔ ∃ v, Y (r,v)) ∧
    (∀ r v, Y (r,v) → test r v) ∧ Depends Y (fun p => key p.1) Prod.snd

/-- The verifier uses one response function of the visible coordinates. -/
def Wins (X : Team R) (key : R → K) (test : R → V → Prop) : Prop :=
  ∃ f : K → V, ∀ r, X r → test r (f (key r))

/-- The falsifier fixes the universal tuple before the response. -/
def Refutes (X : Team R) (test : R → V → Prop) : Prop :=
  ∃ r, X r ∧ ∀ v, ¬test r v

-- Choice extends the answer determined on observed keys to a total function.
theorem supply_iff_wins [Nonempty V] (X : Team R) (test : R → V → Prop) (k : R → K) :
    Supply X test k ↔ Wins X k test := by
  constructor
  · rintro ⟨Y,cov,ok,dep⟩
    have localAnswer (i : K) : ∃ v, ∀ r, X r → k r = i → test r v := by
      by_cases h : ∃ s, X s ∧ k s = i
      · obtain ⟨s,hs,ks⟩ := h
        obtain ⟨v,hv⟩ := (cov s).mp hs
        refine ⟨v,?_⟩
        intro r hr kr
        obtain ⟨w,hw⟩ := (cov r).mp hr
        have e : w = v := dep (r,w) (s,v) hw hv (kr.trans ks.symm)
        exact e ▸ ok r w hw
      · obtain ⟨v⟩ := ‹Nonempty V›
        exact ⟨v,fun r hr e => (h ⟨r,hr,e⟩).elim⟩
    exact ⟨fun i => Classical.choose (localAnswer i),
      fun r hr => Classical.choose_spec (localAnswer (k r)) r hr rfl⟩
  · rintro ⟨f,h⟩
    refine ⟨fun p => X p.1 ∧ p.2 = f (k p.1), ?_, ?_, ?_⟩
    · exact fun r => ⟨fun hr => ⟨f (k r),hr,rfl⟩, fun ⟨_,hr,_⟩ => hr⟩
    · rintro r v ⟨hr,e⟩
      change v = f (k r) at e
      exact e.symm ▸ h r hr
    · exact fun _ _ a b e => a.2.trans ((congrArg f e).trans b.2.symm)

-- Can the parity of two columns be supplied as a function of the first?
def oddPair (r : Bool × Bool) (z : Bool) : Prop := z = (r.1 ^^ r.2)

theorem parity_dependency (X : Team (Bool × Bool)) :
    Supply X oddPair Prod.fst ↔ Depends X Prod.fst Prod.snd := by
  constructor
  · rintro ⟨Y,cov,ok,dep⟩ r s a b e
    obtain ⟨x,hx⟩ := (cov r).mp a
    obtain ⟨y,hy⟩ := (cov s).mp b
    have eq : x = y := dep (r,x) (s,y) hx hy e
    have parityEq : (r.1 ^^ r.2) = (s.1 ^^ s.2) :=
      (ok r x hx).symm.trans (eq.trans (ok s y hy))
    rw [e] at parityEq
    exact (by decide : ∀ i j k : Bool, (i ^^ j) = (i ^^ k) → j = k) _ _ _ parityEq
  · intro dep
    refine ⟨fun p => X p.1 ∧ oddPair p.1 p.2, ?_, fun _ _ h => h.2, ?_⟩
    · exact fun r => ⟨fun h => ⟨r.1 ^^ r.2,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩
    · intro p q a b e
      have t : p.1.2 = q.1.2 := dep _ _ a.1 b.1 e
      have u : p.1.1 = q.1.1 := e
      have v : (p.1.1 ^^ p.1.2) = (q.1.1 ^^ q.1.2) := by rw [t,u]
      exact a.2.trans (v.trans b.2.symm)

-- A visible input can be copied. Hidden, it leaves neither player a pure win.
theorem hidden_bit :
    Wins (fun _ => True) id (@Eq Bool) ∧
    ¬Wins (fun _ => True) (fun _ => ()) (@Eq Bool) ∧
    ¬Refutes (fun _ => True) (@Eq Bool) := by
  refine ⟨⟨id,fun _ _ => rfl⟩,?_,fun ⟨x,_,h⟩ => h x rfl⟩
  rintro ⟨f,h⟩
  exact Bool.false_ne_true ((h false trivial).trans (h true trivial).symm)

/-- Parallel existential moves following two universal inputs. -/
def Branches (left : Bool × Bool → K) (right : Bool × Bool → V)
    (test : Bool × Bool → Bool → Bool → Prop) : Prop :=
  ∃ f : K → Bool, ∃ g : V → Bool, ∀ r, test r (f (left r)) (g (right r))

def parity (goal : Bool → Bool → Bool) (r : Bool × Bool) (a b : Bool) :=
  (a ^^ b) = goal r.1 r.2

-- Each input appears twice in the four equations. Conversely the first
-- row and column determine strategies if the last entry is consistent.
theorem rectangle_iff (goal : Bool → Bool → Bool) :
    Branches Prod.fst Prod.snd (parity goal) ↔
    (goal false false ^^ goal false true) = (goal true false ^^ goal true true) := by
  constructor
  · rintro ⟨f,g,h⟩
    have cell (x y : Bool) : (f x ^^ g y) = goal x y := h (x,y)
    simp only [← cell]
    cases f false <;> cases f true <;> cases g false <;> cases g true <;> decide
  · intro h
    refine ⟨fun x => goal x false, fun y => goal false false ^^ goal false y, ?_⟩
    rintro ⟨x,y⟩
    simp only [parity]
    have last : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (c ^^ (a ^^ b)) = d := by
      decide
    cases x <;> cases y
    · exact (by decide : ∀ a : Bool, (a ^^ (a ^^ a)) = a) _
    · exact (by decide : ∀ a b : Bool, (a ^^ (a ^^ b)) = b) _ _
    · exact (by decide : ∀ a c : Bool, (c ^^ (a ^^ a)) = c) _ _
    · exact last _ _ _ _ h

theorem separate_inputs :
    Branches Prod.fst Prod.snd (parity (· ^^ ·)) ∧
    ¬Branches Prod.fst Prod.snd (parity (· && ·)) ∧
    Branches id Prod.snd (parity (· && ·)) := by
  refine ⟨(rectangle_iff _).mpr rfl,fun h => Bool.false_ne_true ((rectangle_iff _).mp h),
    fun p => p.1 && p.2, fun _ => false, ?_⟩
  intro r
  simp [parity]

end Philosophy.Logic.Studies.Teams
