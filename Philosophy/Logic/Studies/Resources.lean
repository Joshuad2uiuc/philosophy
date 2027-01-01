module

public import Std

/-!
# What survives when premises cannot be copied or reordered?

The two constructions below are independent. The first counts atoms in
intuitionistic linear sequents. The second interprets Lambek types as
languages. The examples and proofs here are our reconstructions.

* Roberto Di Cosmo and Dale Miller, SEP, “Linear Logic”, §§2.1–2.2.
  Compare Frank Pfenning, *Linear Logic*, lecture 24 (2023), §§2–3.
* Greg Restall, SEP, “Substructural Logics”, §§1.2, 2.3 and 3.
  The language clauses and the empty-word problem follow Kuznetsov and
  Speranski, *Infinitary Action Logic with Exponentiation* (2022), §1.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Resources

namespace Linear

/-- Exchange is built in. Only finite counts arise in a successful proof. -/
abbrev Stock (α : Type) := α → Nat

inductive Goal (α : Type) where
  | atom (a : α)
  | tensor (g h : Goal α)
  | offer (g h : Goal α)
  | choose (g h : Goal α)

open Goal
variable {α : Type} [DecidableEq α]

def token (a : α) : Stock α := fun b => if b = a then 1 else 0
def add (X Y : Stock α) : Stock α := fun a => X a + Y a

/-- The left side consists of a linear stock and reusable atoms U, playing
the role of !-assumptions. Tensor splits the stock. Additive conjunction
(&) must be prepared for either request with the very same stock. -/
inductive Proves (U : α → Prop) : Stock α → Goal α → Prop where
  | use (a) : Proves U (token a) (atom a)
  | reuse {a} : U a → Proves U (fun _ => 0) (atom a)
  | split {X Y g h} : Proves U X g → Proves U Y h → Proves U (add X Y) (tensor g h)
  | first {X g h} : Proves U X g → Proves U X (choose g h)
  | second {X g h} : Proves U X h → Proves U X (choose g h)
  | share {X g h} : Proves U X g → Proves U X h → Proves U X (offer g h)

variable {U : α → Prop} {X : Stock α}

/-- Multiplicative goals alone have a single bill of materials. -/
inductive Bill : Goal α → Stock α → Prop where
  | one (a) : Bill (atom a) (token a)
  | pair {g h G H} : Bill g G → Bill h H → Bill (tensor g h) (add G H)

/-- No linear surplus may be discarded. A shortage can be filled only
by a reusable assumption of that kind. -/
def Fits (U : α → Prop) (X G : Stock α) : Prop :=
  ∀ a, X a ≤ G a ∧ (X a < G a → U a)

theorem bill_iff {g : Goal α} {G : Stock α} (bill : Bill g G) :
    Proves U X g ↔ Fits U X G := by
  induction bill generalizing X with
  | one a =>
    constructor
    · intro proof
      cases proof with
      | use => exact fun _ => ⟨Nat.le_refl _, fun h => False.elim (Nat.lt_irrefl _ h)⟩
      | reuse hu =>
        intro b
        by_cases e : b = a
        · subst b
          exact ⟨Nat.zero_le _, fun _ => hu⟩
        · simp [token, e]
    · intro fit
      by_cases zero : X a = 0
      · have empty : X = fun _ => 0 := by
          funext b
          by_cases e : b = a
          · exact e.symm ▸ zero
          · simpa [token, e] using (fit b).1
        rw [empty]
        exact .reuse ((fit a).2 (by simp [zero, token]))
      · have eq : X = token a := by
          funext b
          have h := (fit b).1
          by_cases e : b = a
          · subst b
            simp [token] at h ⊢
            omega
          · simp [token, e] at h ⊢
            exact h
        rw [eq]
        exact .use _
  | @pair g h G H _ _ ih ik =>
    constructor
    · intro proof
      cases proof with
      | split pg ph =>
        intro a
        obtain ⟨left, l⟩ := ih.mp pg a
        obtain ⟨right, r⟩ := ik.mp ph a
        unfold add
        refine ⟨by omega, fun shortage => ?_⟩
        exact Or.elim (show _ ∨ _ from by omega) l r
    · intro fit
      let L := fun a => min (X a) (G a)
      let R := fun a => X a - G a
      have eq : X = add L R := by funext a; unfold add L R; omega
      rw [eq]
      apply Proves.split
      · apply ih.mpr
        intro a
        have k := fit a
        unfold add at k
        unfold L
        exact ⟨by omega, fun _ => k.2 (by omega)⟩
      · apply ik.mpr
        intro a
        have k := fit a
        unfold add at k
        unfold R
        exact ⟨by omega, fun _ => k.2 (by omega)⟩

/-- One ticket can cover either request. Delivering twice needs reuse. -/
theorem one_ticket (U : α → Prop) (a : α) :
    Proves U (token a) (offer (atom a) (atom a)) ∧
    (Proves U (token a) (tensor (atom a) (atom a)) ↔ U a) := by
  refine ⟨.share (.use a) (.use a), ?_⟩
  rw [bill_iff (.pair (.one a) (.one a))]
  constructor
  · intro fit
    exact (fit a).2 (by simp [add, token])
  · intro h b
    by_cases eq : b = a
    · subst b
      simp [add, token, h]
    · simp [add, token, eq]

/-- The placement of the offer changes which resources must be allocated
before the choice. A split outside an offer can still support both plans. -/
theorem distribute {a b c : Goal α} (h : Proves U X (tensor a (offer b c))) :
    Proves U X (offer (tensor a b) (tensor a c)) := by
  cases h with
  | split p q =>
    cases q with
    | share u v => exact .share (.split p u) (.split p v)

/-- Waiting to choose between a and b can save the plan. Requiring the
other part of the split to cover either request makes it impossible. -/
theorem split_too_early (a b : α) (different : a ≠ b) :
    let pick := choose (atom a) (atom b)
    let pay := Proves (fun _ => False) (add (token a) (token b))
    pay (offer (tensor pick (atom b)) (tensor pick (atom a))) ∧
      ¬pay (tensor pick (offer (atom b) (atom a))) := by
  intro pick pay
  refine ⟨.share (.split (.first (.use a)) (.use b)) ?_, ?_⟩
  · have swap : add (token a) (token b) = add (token b) (token a) :=
      funext fun _ => Nat.add_comm ..
    rw [swap]
    exact .split (.second (.use b)) (.use a)
  · intro h
    unfold pay at h
    generalize add (token a) (token b) = Z at h
    cases h with
    | split _ k =>
      cases k with
      | share hb ha =>
        have ub := (bill_iff (.one b)).mp hb a
        have ua := (bill_iff (.one a)).mp ha a
        simp [token, different] at ub ua
        omega

end Linear

namespace Lambek

/-- Words in this variant include the empty word. Restricting residuals
to nonempty candidates gives the alternative for languages without ε. -/
abbrev Language (α : Type) := List α → Prop
variable {α : Type}

def entails (A B : Language α) := ∀ w, A w → B w
def product (A B : Language α) : Language α := fun w =>
  ∃ u v, A u ∧ B v ∧ u ++ v = w
def after (A C : Language α) : Language α := fun v => ∀ u, A u → C (u ++ v)
def before (C B : Language α) : Language α := fun u => ∀ v, B v → C (u ++ v)

/-- A division leaves a gap on a specific side. -/
theorem residuals (A B C : Language α) :
    (entails (product A B) C ↔ entails A (before C B)) ∧
    (entails (product A B) C ↔ entails B (after A C)) := by
  constructor
  · constructor
    · exact fun h u hu v hv => h _ ⟨u, v, hu, hv, rfl⟩
    · rintro h _ ⟨u, v, hu, hv, rfl⟩
      exact h u hu v hv
  · constructor
    · exact fun h v hv u hu => h _ ⟨u, v, hu, hv, rfl⟩
    · rintro h _ ⟨u, v, hu, hv, rfl⟩
      exact h v hv u hu

/-- The transitive verb type (NP ∖ S) / NP consumes the object on its
right, then the subject on its left. -/
theorem transitive_verb (noun sentence : Language α) :
    entails (product (product noun (before (after noun sentence) noun)) noun) sentence := by
  rintro _ ⟨_, obj, ⟨subj, verb, hs, hv, rfl⟩, ho, rfl⟩
  rw [List.append_assoc]
  exact hv obj ho subj hs

/-- One word is a name and a second word is a verb. Exchanging their
positions invalidates the same application of the verb. -/
theorem exchange_fails :
    ∃ noun sentence : Language Bool,
      entails (product noun (after noun sentence)) sentence ∧
      ¬entails (product (after noun sentence) noun) sentence := by
  let noun : Language Bool := fun w => w = [false]
  let sentence : Language Bool := fun w => w = [false, true]
  refine ⟨noun, sentence, (residuals ..).2.mpr (fun _ h => h), ?_⟩
  intro h
  have verb : after noun sentence [true] := by
    rintro _ rfl
    rfl
  have wrong := h _ ⟨[true], [false], verb, rfl, rfl⟩
  simp [sentence] at wrong

def strictBefore (C B : Language α) : Language α := fun u => u ≠ [] ∧ before C B u

/-- With an empty modifier, a modifier of modifiers may directly modify a
noun. Without it, take nouns of length one or at least three. Here genuine
modifiers exist, but a one-letter modifier of modifiers fails on a noun. -/
theorem modifier_boundary :
    (∀ N : Language α, entails (before (before N N) (before N N)) (before N N)) ∧
    (∃ N : Language Unit, ¬N [] ∧ strictBefore N N [(), ()] ∧
      strictBefore (strictBefore N N) (strictBefore N N) [()] ∧ ¬strictBefore N N [()]) := by
  constructor
  · intro N w h
    simpa using h [] (fun _ h => h)
  · let N : Language Unit := fun w => w.length = 1 ∨ 3 ≤ w.length
    have two (w : List Unit) (hw : 2 ≤ w.length) : strictBefore N N w := by
      refine ⟨by intro e; simp [e] at hw, ?_⟩
      intro y hy
      unfold N at hy ⊢
      simp only [List.length_append]
      omega
    refine ⟨N, by simp [N], two _ (by decide), ⟨by decide, ?_⟩, ?_⟩
    · intro w h
      apply two
      have hw := h.1
      cases w with
      | nil => contradiction
      | cons a w => simp
    · intro h
      have bad := h.2 [()] (by simp [N])
      simp [N] at bad

end Lambek
end Philosophy.Logic.Studies.Resources
end
