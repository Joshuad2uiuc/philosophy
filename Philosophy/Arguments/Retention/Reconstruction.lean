module

public import Std

/-!
# Husserl — Retention and the melody

Would knowing which pitch sounds now and which pitches have already sounded suffice to hear the
direction of the last step?
-/

@[expose] public section
namespace Philosophy.Arguments.Retention

/-!
A finite-resolution test of Husserl's melody example. The time index is
a sampling device. No duration is assigned to an act of awareness.
-/
namespace Reconstruction
variable {P A B : Type}

/-- A song takes chronological phase numbers. A presentation uses age,
with zero for the primal impression. Only ages up to the current phase
are consulted. Earlier padding is never visible. -/
def retained (s : Nat → P) : Nat → Nat → P
  | 0, _ => s 0
  | t+1, 0 => s (t+1)
  | t+1, i+1 => retained s t i

theorem now (s : Nat → P) (t : Nat) : retained s t 0 = s t := by
  cases t <;> rfl

/-- Modifying a previous retention preserves which phase it presents. -/
theorem carried (s : Nat → P) (t i k : Nat) :
    retained s (t+k) (i+k) = retained s t i := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- A rival reads the ordered episode directly at the original phases. -/
def spanRead (s : Nat → P) (t i : Nat) := s (t-i)

theorem span_agreement (s : Nat → P) (t i : Nat) (hi : i ≤ t) :
    retained s t i = spanRead s t i := by
  have h := carried s (t-i) 0 i
  rw [Nat.sub_add_cancel hi, Nat.zero_add, now] at h
  exact h

/-- A channel keeps some phases and marks them with temporal information.
The comparison retains multiplicity, even under coarse marks. -/
structure Channel (A : Type) where
  keeps : Nat → Prop
  mark : Nat → A

def live (c : Channel A) (t i : Nat) := i ≤ t ∧ c.keeps i

/-- Two presentations agree when their marked pitch occurrences admit
a bijection. The forward and inverse maps can be arbitrary off the sample. -/
def Matching (c : Channel A) (t : Nat) (u v : Nat → P) :=
  ∃ f g : Nat → Nat,
    (∀ i, live c t i → live c t (f i) ∧ g (f i) = i ∧
      c.mark (f i) = c.mark i ∧ v (f i) = u i) ∧
    (∀ j, live c t j → live c t (g j) ∧ f (g j) = j)

def Same (c : Channel A) (t : Nat) (u v : Nat → P) :=
  Matching c t (retained u t) (retained v t)

theorem extended_equivalent (c : Channel A) (t : Nat) (s : Nat → P) :
    Matching c t (retained s t) (spanRead s t) :=
  ⟨id, id, fun i hi => ⟨hi, rfl, rfl, (span_agreement s t i hi.1).symm⟩,
    fun _ h => ⟨h, rfl⟩⟩

/-- A report that ignores how occurrences were realized gives the same
answer in the two models. This is conditional on the invariance assumption. -/
theorem report_agreement (c : Channel A) (t : Nat) (s : Nat → P) (report : (Nat → P) → B)
    (reads : ∀ u v, Matching c t u v → report u = report v) :
    report (retained s t) = report (spanRead s t) :=
  reads _ _ (extended_equivalent c t s)

/-- Can a single phase be recovered over all possible songs? -/
def Recovers (P : Type) (c : Channel A) (t i : Nat) :=
  ∀ s u : Nat → P, Same c t s u → s (t-i) = u (t-i)

def exposed (c : Channel A) (t i : Nat) :=
  live c t i ∧ ∀ j, live c t j → c.mark j = c.mark i → j = i

theorem read_phase (c : Channel A) (t i : Nat) (h : exposed c t i) :
    Recovers P c t i := by
  rintro s u ⟨f, _, fwd, _⟩
  obtain ⟨live', _, stamp, eq⟩ := fwd i h.1
  rw [h.2 _ live' stamp, span_agreement u _ _ h.1.1, span_agreement s _ _ h.1.1] at eq
  exact eq.symm

/-- Realize a list of age-indexed contents as an actual stream. -/
def realize (t : Nat) (v : Nat → P) (k : Nat) := v (t-k)

theorem realized (v : Nat → P) (i t : Nat) (h : i ≤ t) :
    retained (realize t v) t i = v i := by
  rw [span_agreement _ _ _ h]
  unfold spanRead realize
  rw [show t - (t - i) = i by omega]

theorem lost_phase (lo hi : P) (diff : lo ≠ hi) (c : Channel A)
    (t i : Nat) (hi' : i ≤ t) (missing : ¬ live c t i) :
    ¬ Recovers P c t i := by
  intro read
  let a := fun _ : Nat => lo
  let b := fun k => if k = i then hi else lo
  have same : Same c t (realize t a) (realize t b) := by
    refine ⟨id, id, ?_, fun _ h => ⟨h, rfl⟩⟩
    intro j hj
    refine ⟨hj, rfl, rfl, ?_⟩
    have ne : j ≠ i := by rintro rfl; exact missing hj
    change retained _ _ j = _
    rw [realized _ j t hj.1, realized _ j t hj.1]
    exact ite_eq_right ne
  have h := read _ _ same
  unfold realize at h
  rw [show t - (t - i) = i by omega] at h
  exact diff (h.trans (ite_eq_left rfl))

def exchange (i j k : Nat) := if k = i then j else if k = j then i else k

theorem inverse (i j k : Nat) : exchange i j (exchange i j k) = k := by
  unfold exchange
  grind

/-- Swapping equally marked occurrences gives the same presentation.
Even an exact count of repeated pitches cannot defeat this witness. -/
theorem swap_same (c : Channel A) (t i j : Nat)
    (hi : live c t i) (hj : live c t j) (eq : c.mark i = c.mark j)
    (v : Nat → P) :
    Same c t (realize t v) (realize t (v ∘ exchange i j)) := by
  have kept (k) (h : live c t k) :
      live c t (exchange i j k) ∧ c.mark (exchange i j k) = c.mark k := by
    unfold exchange
    split
    · subst k; exact ⟨hj, eq.symm⟩
    · split
      · subst k; exact ⟨hi, eq⟩
      · exact ⟨h, rfl⟩
  refine ⟨exchange i j, exchange i j, ?_, fun k h => ⟨(kept k h).1, inverse i j k⟩⟩
  intro k h
  obtain ⟨keeps, label⟩ := kept k h
  refine ⟨keeps, inverse i j k, label, ?_⟩
  rw [realized _ _ t keeps.1, realized _ _ t h.1, Function.comp_apply, inverse]

theorem recovery_iff (lo hi : P) (diff : lo ≠ hi) (c : Channel A) (t i : Nat)
    (age : i ≤ t) : Recovers P c t i ↔ exposed c t i := by
  refine ⟨?_, read_phase c t i⟩
  intro read
  have keep : live c t i := Classical.byContradiction fun no =>
    lost_phase lo hi diff c t i age no read
  refine ⟨keep, ?_⟩
  intro j hj eq
  apply Classical.byContradiction
  intro ne
  let v := fun k => if k = i then lo else hi
  have h := read _ _ (swap_same c t i j keep hj eq.symm v)
  unfold realize at h
  rw [show t - (t - i) = i by omega, Function.comp_apply] at h
  simp [exchange, v, ne] at h
  exact diff h

def Resolves (P : Type) (c : Channel A) (t : Nat) :=
  ∀ i, i ≤ t → Recovers P c t i

theorem order_iff (lo hi : P) (diff : lo ≠ hi) (c : Channel A) (t : Nat) :
    Resolves P c t ↔
    (∀ i, i ≤ t → c.keeps i) ∧
    (∀ i j, i ≤ t → j ≤ t → c.mark i = c.mark j → i = j) := by
  constructor
  · intro all
    have e (i) (h : i ≤ t) := (recovery_iff lo hi diff c t i h).mp (all i h)
    exact ⟨fun i h => (e i h).1.2, fun i j hi' hj eq => (e j hj).2 i (e i hi').1 eq⟩
  · rintro ⟨keep, marks⟩ i h
    exact read_phase c t i ⟨⟨h, keep i h⟩, fun j hj eq => marks j i hj.1 h eq⟩

def horizon (k : Nat) : Channel Nat := ⟨fun i => i < k, id⟩

theorem horizon_iff (lo hi : P) (diff : lo ≠ hi) (t k : Nat) :
    Resolves P (horizon k) t ↔ t < k := by
  rw [order_iff lo hi diff]
  exact ⟨fun h => h.1 t (Nat.le_refl t),
    fun h => ⟨fun _ le => Nat.lt_of_le_of_lt le h, fun _ _ _ _ eq => eq⟩⟩

/-- Perceiving the most recent interval requires much less. -/
theorem last_pair (s u : Nat → P) (t : Nat) (later : 1 ≤ t)
    (h : Same (horizon 2) t s u) : (s (t-1), s t) = (u (t-1), u t) := by
  have read (i) (hi : i ≤ t) (small : i < 2) : Recovers P (horizon 2) t i :=
    read_phase _ t i ⟨⟨hi, small⟩, fun _ _ eq => eq⟩
  exact Prod.ext (read 1 later (by decide) _ _ h) (read 0 (Nat.zero_le _) (by decide) _ _ h)

def pastPresent : Channel Bool := ⟨fun _ => True, fun i => decide (i = 0)⟩
def pattern (i : Nat) : Nat := if i = 1 then 2 else if i = 2 then 0 else 1

/-- Exchanging the first two of three phases preserves the present pitch
and the entire unordered past, yet reverses the last interval. -/
theorem three_phases :
    ∃ s u : Nat → Nat, Same pastPresent 2 s u ∧ s 2 = u 2 ∧
      s 2 < s 1 ∧ u 1 < u 2 ∧ ¬ Same (horizon 2) 2 s u ∧ ¬ Resolves Nat (horizon 2) 2 := by
  let s := realize 2 pattern
  let u := realize 2 (pattern ∘ exchange 1 2)
  have same := swap_same pastPresent 2 1 2 ⟨by decide, trivial⟩ ⟨by decide, trivial⟩ rfl pattern
  have ne : s 1 ≠ u 1 := by decide +revert
  refine ⟨s, u, same, rfl, by decide +revert, by decide +revert,
    fun h => ne (congrArg Prod.fst (last_pair _ _ 2 (by decide) h)), ?_⟩
  rw [horizon_iff 0 1 (by decide)]
  decide

theorem bare_now (lo hi : P) (diff : lo ≠ hi) (t : Nat) :
    Resolves P (horizon 1) t ↔ t = 0 := by
  rw [horizon_iff lo hi diff]
  omega

end Reconstruction

end Philosophy.Arguments.Retention
end
