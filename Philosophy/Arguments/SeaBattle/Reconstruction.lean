module

public import Std

/-!
# Aristotle — Tomorrow’s sea battle

If yesterday’s prediction is true, was the outcome already inevitable yesterday?
-/

@[expose] public section
namespace Philosophy.Arguments.SeaBattle

namespace Reconstruction

/-- A history supplies the state of affairs at each date. Alternatives
at t agree on the entire segment up to and including t. -/
abbrev Record (H S : Type) := H → Nat → S
abbrev Event (H : Type) := H → Bool
variable {H S : Type} (s : Record H S) (t : Nat) (h : H)

def Together (k : H) := ∀ i, i ≤ t → s h i = s k i
def Box (p : H → Prop) := ∀ k, Together s t h k → p k
def Settled (p : Event H) (b : Bool) := Box s t h (fun k => p k = b)
def Decided (p : Event H) := Settled s t h p true ∨ Settled s t h p false
def Split (p : Event H) :=
  (∃ u, Together s t h u ∧ p u = true) ∧ (∃ v, Together s t h v ∧ p v = false)

theorem self : Together s t h h := fun _ _ => rfl

theorem earlier {u : Nat} {k : H} (le : t ≤ u) (e : Together s u h k) :
    Together s t h k := fun i hi => e i (Nat.le_trans hi le)

theorem persists (p : Event H) (b : Bool) {u : Nat}
    (le : t ≤ u) (fixed : Settled s t h p b) : Settled s u h p b :=
  fun k hk => fixed k (earlier s t h le hk)

theorem scope (p : Event H) : Box s t h (fun k => p k = true ∨ p k = false) := by
  intro k _
  cases p k <;> simp

theorem decided_iff (p : Event H) :
    Decided s t h p ↔ ∀ k, Together s t h k → p k = p h := by
  constructor
  · intro d k hk
    rcases d with a | a <;> exact (a k hk).trans (a h (self s t h)).symm
  · intro all
    cases e : p h
    · exact Or.inr (fun k hk => (all k hk).trans e)
    · exact Or.inl (fun k hk => (all k hk).trans e)

theorem open_iff (p : Event H) : Split s t h p ↔ ¬ Decided s t h p := by
  constructor
  · rintro ⟨⟨u,hu,hp⟩,⟨v,hv,hq⟩⟩ (yes|no)
    · have e := yes v hv
      simp [hq] at e
    · have e := no u hu
      simp [hp] at e
  · intro n
    constructor
    · apply Classical.byContradiction
      intro absent
      apply n
      right
      intro u hu
      have never : p u ≠ true := fun e => absent ⟨u,hu,e⟩
      simpa using never
    · apply Classical.byContradiction
      intro absent
      apply n
      left
      intro v hv
      have never : p v ≠ false := fun e => absent ⟨v,hv,e⟩
      simpa using never

/-- Signed endorsement of the pair 'will happen' and 'will not happen'.
A standard may withhold both. -/
abbrev Standard (H : Type) := H → Bool → Prop

def Bivalent (v : Standard H) (k : H) := v k true ∨ v k false
def Accurate (p : Event H) (v : Standard H) := ∀ k b, v k b → p k = b
def Fixed (v : Standard H) := ∀ k, Together s t h k → ∀ b, v h b → v k b

def Along (p : Event H) : Standard H := fun k b => p k = b
def Super (p : Event H) : Standard H := fun k b => Settled s t k p b

theorem exclusive (p : Event H) (v : Standard H) (a : Accurate p v) (k : H) :
    ¬ (v k true ∧ v k false) := by
  rintro ⟨yes,no⟩
  have bad := (a k true yes).symm.trans (a k false no)
  contradiction

theorem along_laws (p : Event H) : Accurate p (Along p) ∧ ∀ k, Bivalent (Along p) k := by
  refine ⟨fun _ _ e => e, fun k => ?_⟩
  unfold Bivalent Along
  cases p k <;> simp

theorem along_fixed (p : Event H) : Fixed s t h (Along p) ↔ Decided s t h p := by
  rw [decided_iff]
  exact ⟨fun f k hk => f k hk _ rfl, fun d k hk _ e => (d k hk).trans e⟩

theorem super_laws (p : Event H) : Accurate p (Super s t p) ∧
    Fixed s t h (Super s t p) ∧ (Bivalent (Super s t p) h ↔ Decided s t h p) := by
  refine ⟨fun k _ d => d k (self s t k), ?_, Iff.rfl⟩
  intro k hk b d z hz
  apply d z
  exact fun i hi => (hk i hi).trans (hz i hi)

theorem greatest (p : Event H) (v : Standard H) (a : Accurate p v)
    (f : Fixed s t h v) (b : Bool) (endorsed : v h b) : Super s t p h b :=
  fun k hk => a k b (f k hk b endorsed)

theorem fatalist (p : Event H) :
    (∃ v, Accurate p v ∧ Fixed s t h v ∧ Bivalent v h) ↔ Decided s t h p := by
  constructor
  · rintro ⟨v,a,f,yes|no⟩
    · exact Or.inl (greatest s t h p v a f true yes)
    · exact Or.inr (greatest s t h p v a f false no)
  · intro d
    exact ⟨Along p, (along_laws p).1, (along_fixed s t h p).mpr d, (along_laws p).2 h⟩

/-- Being right in the actual history cannot replace reliability on
alternatives. A fixed prediction can coincide with the actual result. -/
theorem lucky (p : Event H) (openNow : Split s t h p) :
    ∃ v, (∀ k, Bivalent v k) ∧ Fixed s t h v ∧ (∀ b, v h b ↔ p h = b) ∧
      ¬ Accurate p v := by
  let v : Standard H := fun _ b => p h = b
  have fixed : Fixed s t h v := fun _ _ _ e => e
  have total : ∀ k, Bivalent v k := fun _ => (along_laws p).2 h
  exact ⟨v,total,fixed,fun _ => Iff.rfl, fun a =>
    (open_iff s t h p).mp openNow ((fatalist s t h p).mp ⟨v,a,fixed,total h⟩)⟩

/-- The date belongs to the content. A prior prediction token and its
accuracy need not have the same temporal dependence. -/
def Dated (d : Nat) (test : S → Bool) : Event H := fun k => test (s k d)

theorem when_it_is (d : Nat) (test : S → Bool) (elapsed : d ≤ t) :
    Decided s t h (Dated s d test) := by
  rw [decided_iff]
  exact fun k hk => congrArg test (hk d elapsed).symm

theorem record_iff (said p : Event H) (past : Decided s t h said) :
    Decided s t h (fun k => decide (said k = p k)) ↔ Decided s t h p := by
  rw [decided_iff, decided_iff]
  have hard := (decided_iff s t h said).mp past
  constructor
  · intro d k hk
    have e := d k hk
    rw [hard k hk] at e
    cases a : said h <;> cases b : p h <;> cases c : p k <;> simp_all
  · intro d k hk
    rw [hard k hk, d k hk]

/-- Globalizing the inference for all Boolean tests of a future state
eliminates all divergence of the recorded future. -/
def UniqueFuture := ∀ k, Together s t h k → ∀ d, t < d → s k d = s h d

theorem all_dates [DecidableEq S] :
    (∀ d, t < d → ∀ test, Decided s t h (Dated s d test)) ↔ UniqueFuture s t h := by
  constructor
  · intro all k hk d hd
    have e := (decided_iff _ _ _ _).mp
      (all d hd (fun x => decide (x = s h d))) k hk
    simpa [Dated] using e
  · intro u d hd test
    rw [decided_iff]
    exact fun k hk => congrArg test (u k hk d hd)

variable {A : Type}

/-- A nonempty choice cell guarantees the result through every
continuation selected by the act. -/
def Ensures (action : H → A) (p : Event H) (a : A) (b : Bool) :=
  (∃ k, Together s t h k ∧ action k = a) ∧
    ∀ k, Together s t h k → action k = a → p k = b

def Control (action : H → A) (p : Event H) :=
  (∃ a, Ensures s t h action p a true) ∧ (∃ a, Ensures s t h action p a false)

theorem control_opens (action : H → A) (p : Event H) (c : Control s t h action p) :
    Split s t h p := by
  obtain ⟨⟨_,⟨u,hu,eu⟩,yes⟩,⟨_,⟨v,hv,ev⟩,no⟩⟩ := c
  exact ⟨⟨u,hu,yes u hu eu⟩, ⟨v,hv,no v hv ev⟩⟩

namespace Fleet

structure Voyage where
  forecast : Bool
  sail : Bool
  wind : Bool

/-- At date 0 the prediction is made, at 1 deliberation is open, at
2 the sailing order is public and at 3 the battle outcome is recorded. -/
def trace (p : Event Voyage) (v : Voyage) : Nat → Bool
  | 0 => v.forecast
  | 1 => false
  | 2 => v.sail
  | _ + 3 => p v

def actual : Voyage := ⟨true,true,true⟩

theorem live (p : Event Voyage) (a b : Bool) :
    Together (trace p) 1 actual ⟨true,a,b⟩ := by
  intro i hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem by_order : Control (trace Voyage.sail) 1 actual Voyage.sail Voyage.sail :=
  ⟨⟨true, ⟨_, live _ true true, rfl⟩, fun _ _ e => e⟩,
   ⟨false, ⟨_, live _ false true, rfl⟩, fun _ _ e => e⟩⟩

theorem sea_battle :
    let r := trace Voyage.sail
    let p := Voyage.sail
    Box r 1 actual (fun k => p k = true ∨ p k = false) ∧
    Split r 1 actual p ∧ Bivalent (Along p) actual ∧ ¬ Fixed r 1 actual (Along p) ∧
    Fixed r 1 actual (Super r 1 p) ∧ ¬ Bivalent (Super r 1 p) actual ∧
    Decided r 1 actual Voyage.forecast ∧
    ¬ Decided r 1 actual (fun k => decide (k.forecast = p k)) ∧
    Settled r 3 actual p true := by
  let r := trace Voyage.sail
  let p := Voyage.sail
  have branches := control_opens r 1 actual _ _ by_order
  have openNow := (open_iff _ _ _ _).mp branches
  have earlierCall : Decided r 1 actual Voyage.forecast :=
    when_it_is r 1 actual 0 id (by decide)
  have superFacts := super_laws r 1 actual p
  exact ⟨scope r 1 actual p, branches, (along_laws p).2 _,
    mt (along_fixed _ _ _ _).mp openNow, superFacts.2.1,
    mt superFacts.2.2.mp openNow, earlierCall,
    mt (record_iff r 1 actual _ p earlierCall).mp openNow, fun k hk => (hk 3 (by decide)).symm⟩

theorem by_wind :
    Split (trace Voyage.wind) 1 actual Voyage.wind ∧
    ∀ a b, ¬ Ensures (trace Voyage.wind) 1 actual Voyage.sail Voyage.wind a b := by
  refine ⟨⟨⟨_, live _ true true,rfl⟩, ⟨_, live _ true false,rfl⟩⟩, ?_⟩
  intro a b h
  have e : (!b) = b := h.2 _ (live _ a (!b)) rfl
  cases b <;> contradiction

end Fleet
end Reconstruction

end Philosophy.Arguments.SeaBattle
end
