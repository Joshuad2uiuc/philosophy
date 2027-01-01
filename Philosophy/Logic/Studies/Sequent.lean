module

public import Init

/-!
# How many conclusions may a proof carry?

Jan von Plato, *The Development of Proof Theory*, §§4 and 7, discusses
Gentzen's single and multiple conclusions and Ketonen's invertible rules.
Compare Gentzen, *Investigations into Logical Deduction*, III §§1–2.

This presentation keeps atoms, conjunction and negation. Initial sequents
allow side formulas. Exchange permits any finite permutation. Following
the later invertible presentation, left conjunction exposes both conjuncts.
Cut is optional. We prove its admissibility in the multiple-conclusion
fragment by rebuilding a cut-free proof of each valid sequent.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Sequent

inductive Formula where
  | atom (i : Nat)
  | neg (a : Formula)
  | conj (a b : Formula)

open Formula
abbrev Context := List Formula

inductive Width where
  | single
  | multiple

/-- A succedent with at most one formula may also be empty. -/
def Fits (m : Width) (Δ : Context) := m = .multiple ∨ Δ.length ≤ 1

/-- Γ ⇒ Δ. Rules can increase the number of conclusions only at
initial sequents, right negation, weakening from the empty succedent
or a cut. In a single-conclusion cut the first premise has no side goal. -/
inductive Derives (m : Width) (cuts : Bool) : Context → Context → Prop where
  | init {Γ Δ i} : Fits m Δ → atom i ∈ Γ → atom i ∈ Δ → Derives m cuts Γ Δ
  | left {Γ Γ' Δ} : Γ.Perm Γ' → Derives m cuts Γ Δ → Derives m cuts Γ' Δ
  | right {Γ Δ Δ'} : Δ.Perm Δ' → Derives m cuts Γ Δ → Derives m cuts Γ Δ'
  | emptyRight {Γ a} : Derives m cuts Γ [] → Derives m cuts Γ [a]
  | negLeft {Γ Δ a} : Derives m cuts Γ (a :: Δ) → Derives m cuts (neg a :: Γ) Δ
  | negRight {Γ Δ a} : Fits m (neg a :: Δ) → Derives m cuts (a :: Γ) Δ →
      Derives m cuts Γ (neg a :: Δ)
  | conjLeft {Γ Δ a b} : Derives m cuts (a :: b :: Γ) Δ →
      Derives m cuts (conj a b :: Γ) Δ
  | conjRight {Γ Δ a b} : Derives m cuts Γ (a :: Δ) → Derives m cuts Γ (b :: Δ) →
      Derives m cuts Γ (conj a b :: Δ)
  | cut {Γ Δ Ξ Λ a} : cuts = true → Derives m cuts Γ (a :: Δ) →
      Derives m cuts (a :: Ξ) Λ → Derives m cuts (Γ ++ Ξ) (Δ ++ Λ)

variable {Γ Δ Ξ Λ : Context} {a b : Formula} {m : Width} {cuts : Bool}

theorem width (h : Derives m cuts Γ Δ) : Fits m Δ := by
  induction h with
  | init ok _ _ | negRight ok _ _ => exact ok
  | left _ _ ih | conjLeft _ ih => exact ih
  | right e _ ih => exact ih.imp_right (fun h => e.length_eq ▸ h)
  | emptyRight => exact Or.inr (Nat.le_refl 1)
  | negLeft _ ih => exact ih.imp_right (fun h => Nat.le_trans (Nat.le_succ _) h)
  | conjRight _ _ ih _ => exact ih
  | cut _ _ _ ih jh =>
    rcases ih with h | small
    · exact Or.inl h
    · exact jh.imp_right (fun h => by
        rw [List.length_append, Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ small),
          Nat.zero_add]
        exact h)

/-! ## Two stages

At the later stage the valuation is Boolean. At the earlier stage
no atom has been established yet. Negation requires falsity even at
the later stage. This small family of models suffices to separate the
two calculi. We only use the earlier stage for single conclusions.
-/

def eval (v : Nat → Bool) (late : Bool) : Formula → Bool
  | atom i => late && v i
  | neg p => !eval v true p
  | conj p q => eval v late p && eval v late q

theorem persist (v : Nat → Bool) (late : Bool) (p : Formula) :
    eval v late p = true → eval v true p = true := by
  induction p with
  | atom => simp [eval]
  | neg => exact id
  | conj _ _ ih jh =>
    simp only [eval, Bool.and_eq_true]
    exact fun h => ⟨ih h.1, jh h.2⟩

def Side (v : Nat → Bool) (late value : Bool) (Γ : Context) :=
  ∀ p ∈ Γ, eval v late p = value

variable {v : Nat → Bool} {late value : Bool}

theorem side_cons :
    Side v late value (a :: Γ) ↔ eval v late a = value ∧ Side v late value Γ := by
  simp [Side]

theorem side_append :
    Side v late value (Γ ++ Δ) ↔ Side v late value Γ ∧ Side v late value Δ := by
  simp [Side, or_imp, forall_and]

theorem side_perm (e : Γ.Perm Δ) (h : Side v late value Γ) : Side v late value Δ :=
  fun p hp => h p (e.mem_iff.mpr hp)

/-- No derivation admits a stage where all assumptions hold and every
conclusion fails. The delicate rule is right negation. -/
theorem sound (h : Derives m cuts Γ Δ) (v : Nat → Bool) (late : Bool)
    (ok : m = .multiple → late = true)
    (l : Side v late true Γ) (r : Side v late false Δ) : False := by
  induction h generalizing late with
  | init _ i j => exact Bool.false_ne_true ((r _ j).symm.trans (l _ i))
  | left e _ ih => exact ih late ok (side_perm e.symm l) r
  | right e _ ih => exact ih late ok l (side_perm e.symm r)
  | emptyRight _ ih => exact ih late ok l (by simp [Side])
  | negLeft _ ih =>
    obtain ⟨n, t⟩ := side_cons.mp l
    simp only [eval, Bool.not_eq_true'] at n
    refine ih late ok t (side_cons.mpr ⟨?_, r⟩)
    exact Bool.eq_false_iff.mpr (fun a => Bool.false_ne_true (n.symm.trans (persist _ _ _ a)))
  | @negRight Γ Δ a fits _ ih =>
    obtain ⟨n, t⟩ := side_cons.mp r
    have later : Side v true false Δ := by
      rcases fits with multiple | small
      · exact ok multiple ▸ t
      · have empty : Δ = [] := by simpa using small
        simp [empty, Side]
    exact ih true (fun _ => rfl)
      (side_cons.mpr ⟨by simpa [eval] using n, fun p hp => persist _ _ _ (l p hp)⟩) later
  | conjLeft _ ih =>
    obtain ⟨both, rest⟩ := side_cons.mp l
    obtain ⟨x, y⟩ := Bool.and_eq_true _ _ |>.mp both
    exact ih late ok (side_cons.mpr ⟨x, side_cons.mpr ⟨y, rest⟩⟩) r
  | conjRight _ _ ih jh =>
    obtain ⟨both, rest⟩ := side_cons.mp r
    simp only [eval, Bool.and_eq_false_iff] at both
    exact both.elim (fun x => ih late ok l (side_cons.mpr ⟨x, rest⟩))
      (fun y => jh late ok l (side_cons.mpr ⟨y, rest⟩))
  | @cut _ _ _ _ p _ _ _ ih jh =>
    obtain ⟨u, w⟩ := side_append.mp l
    obtain ⟨x, y⟩ := side_append.mp r
    cases e : eval v late p with
    | false => exact ih late ok u (side_cons.mpr ⟨e, x⟩)
    | true => exact jh late ok (side_cons.mpr ⟨e, w⟩) y

/-! ## Classical completeness without cut

Process the two lists from the front. Move atoms to a separate list
on their original side. If no atom is shared at a leaf, making exactly
the left atoms true refutes the sequent.
-/

def Valid (Γ Δ : Context) :=
  ∀ v, Side v true true Γ → Side v true false Δ → False

theorem atomic_leaf (l r : List Nat) (h : Valid (l.map atom) (r.map atom)) :
    Derives .multiple false (l.map atom) (r.map atom) := by
  cases e : r.any l.contains with
  | true =>
    obtain ⟨i, ir, il⟩ := List.any_eq_true.mp e
    exact .init (i := i) (Or.inl rfl)
      (List.mem_map_of_mem (List.contains_iff_mem.mp il)) (List.mem_map_of_mem ir)
  | false =>
    exfalso
    apply h l.contains
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      simpa [eval] using hi
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      apply Bool.eq_false_iff.mpr
      intro a
      have bad := List.any_eq_true.mpr
        (show ∃ i ∈ r, l.contains i = true from ⟨i, hi, by simpa [eval] using a⟩)
      exact Bool.false_ne_true (e.symm.trans bad)

def size : Formula → Nat
  | atom _ => 1
  | neg p => size p + 1
  | conj p q => size p + size q + 1

def weight : Context → Nat
  | [] => 0
  | p :: ps => size p + weight ps

theorem weight_zero (Γ : Context) (h : weight Γ = 0) : Γ = [] := by
  cases Γ with
  | nil => rfl
  | cons p => cases p <;> simp [weight, size] at h

theorem step_bound {n x y : Nat} (h : y ≤ n.succ) (e : x + 1 = y) : x ≤ n :=
  Nat.le_of_succ_le_succ (show x + 1 ≤ n.succ by rw [e]; exact h)

theorem branch_bound {n x y : Nat} (h : y ≤ n.succ) (d : Nat) (e : x + d + 1 = y) : x ≤ n :=
  Nat.le_trans (Nat.le_add_right x d) (step_bound h e)

theorem decompose (n : Nat) (Γ Δ : Context) (l r : List Nat)
    (bound : weight Γ + weight Δ ≤ n)
    (h : Valid (Γ ++ l.map atom) (Δ ++ r.map atom)) :
    Derives .multiple false (Γ ++ l.map atom) (Δ ++ r.map atom) := by
  induction n generalizing Γ Δ l r with
  | zero =>
    obtain ⟨x, y⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    obtain rfl := weight_zero Γ x
    obtain rfl := weight_zero Δ y
    exact atomic_leaf l r h
  | succ n ih =>
    cases Γ with
    | cons p Γ =>
      cases p with
      | atom i =>
        apply Derives.left List.perm_middle
        apply ih Γ Δ (i :: l) r
        · apply step_bound bound
          simp only [weight, size, Nat.add_comm, Nat.add_left_comm]
        exact fun v t f => h v (side_perm List.perm_middle t) f
      | neg a =>
        apply Derives.negLeft
        apply ih Γ (a :: Δ) l r
        · apply step_bound bound
          simp only [weight, size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        intro v t f
        obtain ⟨x, y⟩ := side_cons.mp f
        exact h v (side_cons.mpr ⟨by simp [eval, x], t⟩) y
      | conj a b =>
        apply Derives.conjLeft
        apply ih (a :: b :: Γ) Δ l r
        · apply step_bound bound
          simp only [weight, size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        intro v t f
        obtain ⟨x, y⟩ := side_cons.mp t
        obtain ⟨z, u⟩ := side_cons.mp y
        exact h v (side_cons.mpr ⟨by simp [eval, x, z], u⟩) f
    | nil =>
      cases Δ with
      | nil => exact atomic_leaf l r h
      | cons p Δ =>
        cases p with
        | atom i =>
          apply Derives.right List.perm_middle
          apply ih [] Δ l (i :: r)
          · apply step_bound bound
            simp only [weight, size, Nat.add_comm, Nat.add_left_comm]
          exact fun v t f => h v t (side_perm List.perm_middle f)
        | neg a =>
          apply Derives.negRight (Or.inl rfl)
          apply ih [a] Δ l r
          · apply step_bound bound
            simp only [weight, size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          intro v t f
          obtain ⟨x, y⟩ := side_cons.mp t
          exact h v y (side_cons.mpr ⟨by simp [eval, x], f⟩)
        | conj a b =>
          apply Derives.conjRight
          · apply ih [] (a :: Δ) l r
            · apply branch_bound bound (size b)
              simp only [weight, size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            intro v t f
            obtain ⟨x, y⟩ := side_cons.mp f
            exact h v t (side_cons.mpr ⟨by simp [eval, x], y⟩)
          · apply ih [] (b :: Δ) l r
            · apply branch_bound bound (size a)
              simp only [weight, size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            intro v t f
            obtain ⟨x, y⟩ := side_cons.mp f
            exact h v t (side_cons.mpr ⟨by simp [eval, x], y⟩)

theorem complete (h : Valid Γ Δ) : Derives .multiple false Γ Δ := by
  simpa using decompose _ Γ Δ [] [] (Nat.le_refl _) (by simpa using h)

/-- Reconstruct a cut-free proof from the validity of the endsequent.
This does not count steps or claim to preserve the original proof tree. -/
theorem eliminate_cut (h : Derives .multiple true Γ Δ) : Derives .multiple false Γ Δ :=
  complete fun v => sound h v true (fun _ => rfl)

/-- Extra assumptions or extra alternative conclusions preserve derivability.
List inclusion ignores multiplicity, so this also admits contraction. -/
theorem structural (h : Derives .multiple false Γ Δ) (l : Γ ⊆ Ξ) (r : Δ ⊆ Λ) :
    Derives .multiple false Ξ Λ :=
  complete fun v x y => sound h v true (fun _ => rfl)
    (fun p i => x p (l i)) (fun p j => y p (r j))

/-- One repeated assumption may be removed. Replacing the repetition by
a different assumption makes deletion unsafe, even if cuts are available. -/
theorem contraction_boundary :
    (∀ (p : Formula) (Γ Δ : Context), Derives .multiple false (p :: p :: Γ) Δ →
      Derives .multiple false (p :: Γ) Δ) ∧
    Derives .multiple false [atom 0, atom 1] [atom 0] ∧
    ¬Derives .multiple true [atom 1] [atom 0] := by
  refine ⟨?_, .init (i := 0) (Or.inl rfl) (.head _) (.head _), ?_⟩
  · intro p Γ Δ h
    apply structural h _ (fun _ x => x)
    intro a e
    exact (List.mem_cons.mp e).elim (fun same => List.mem_cons.mpr (Or.inl same)) id
  · intro h
    exact sound h (fun i => i == 1) true (fun _ => rfl)
      (side_cons.mpr ⟨rfl, fun _ e => nomatch e⟩) (side_cons.mpr ⟨rfl, fun _ e => nomatch e⟩)

/-- In the classical proof the intermediate sequent is ⇒ ¬p, p.
The two-stage valuation makes p true only later, so ¬¬p already holds
at the earlier stage while p does not. -/
theorem double_negation (i : Nat) :
    Derives .single false [atom i] [neg (neg (atom i))] ∧
    Derives .multiple false [neg (neg (atom i))] [atom i] ∧
    ¬Derives .single true [neg (neg (atom i))] [atom i] := by
  constructor
  · exact .negRight (Or.inr (Nat.le_refl 1))
      (.negLeft (.init (i := i) (Or.inr (Nat.le_refl 1)) (by simp) (by simp)))
  constructor
  · exact .negLeft (.negRight (Or.inl rfl)
      (.init (i := i) (Or.inl rfl) (by simp) (by simp)))
  · intro h
    exact sound h (fun _ => true) false (fun e => nomatch e)
      (by simp [Side, eval]) (by simp [Side, eval])

end Philosophy.Logic.Studies.Sequent
