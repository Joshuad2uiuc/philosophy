module

public import Philosophy.Arguments.Incompatibility.Reconstruction

/-!
# Brandom — Incompatibility and inference

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Incompatibility

/-!
## Alternative premises

Can one restrict auxiliary challenges to finite sets?
-/

namespace Alternatives
open Reconstruction
variable {A : Type} {B : Rule A}
def test (B : Rule A) (X : Ctx A) (p : A) :=
  ∀ ys, B (plus (listed ys) (one p)) → B (plus (listed ys) X)
def trigger (B : Rule A) :=
  ∀ Z p, ¬ B Z → B (plus Z (one p)) →
    ∃ ys, sub (listed ys) Z ∧ B (plus (listed ys) (one p))

theorem transfer (up : Persists B) (t : trigger B) (X : Ctx A) (p : A) :
    test B X p ↔ Entails B X [p] := by
  rw [singleton]
  constructor
  · intro h Z clash
    by_cases z : B Z
    · exact up (fun _ hz => .inl hz) z
    obtain ⟨ys,s,c⟩ := t Z p z clash
    exact up (fun a ha => ha.imp (s a) id) (h ys c)
  · exact fun h ys => h (listed ys)

theorem sufficient (up : Persists B) (f : Finitary B) : trigger B := by
  classical
  intro Z p _ c
  obtain ⟨ys,s,h⟩ := f _ c
  refine ⟨ys.filter (fun a => decide (Z a)),?_,up ?_ h⟩
  · exact fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2
  · intro a ha
    rcases s a ha with z | eq
    · exact Or.inl (List.mem_filter.mpr ⟨ha,decide_eq_true z⟩)
    · exact Or.inr eq

def zero : Rule Nat := fun Z => unbounded Z ∧ Z 0

theorem bounded {m : Nat} (ys : List Nat) (h : m ∈ ys) : m ≤ ys.sum := by
  induction ys with
  | nil => cases h
  | cons a ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with eq | m'
    · omega
    · have := ih m'
      omega

theorem failure : Persists zero ∧ test zero (listed []) 0 ∧ ¬ Entails zero (listed []) [0] := by
  refine ⟨fun s h => ⟨infinitary.1 s h.1,s 0 h.2⟩,?_,?_⟩
  · intro ys h
    obtain ⟨m,gt,mem⟩ := h.1 ys.sum
    rcases mem with hm | eq
    · exact False.elim (Nat.not_le_of_gt gt (bounded ys hm))
    · change m = 0 at eq
      omega
  · intro h
    have c := (Reconstruction.singleton ..).mp h (fun a => a ≠ 0)
      ⟨fun n => ⟨n+1,Nat.lt_succ_self _,Or.inl (Nat.succ_ne_zero _)⟩,Or.inr rfl⟩
    have := c.2
    simp [plus,listed] at this

theorem strict : trigger unbounded ∧ ¬ Finitary unbounded := by
  refine ⟨?_,infinitary.2.2.2⟩
  intro Z p good h
  exfalso
  apply good
  intro n
  obtain ⟨m,hlt,mem⟩ := h (n+p)
  rcases mem with z | rfl
  · exact ⟨m,by omega,z⟩
  · omega
end Alternatives

/-!
## Boundary case

Does checking every compound against every old context preserve old inferences?
-/

namespace Boundary
open Reconstruction Reconstruction.Claim
variable {A : Type}
def embed (x : Ctx A) : Ctx (List A) := fun l => ∃ a, x a ∧ l = [a]
def flat (z : Ctx (List A)) : Ctx A := fun a => ∃ l, z l ∧ a ∈ l

theorem retract (x : Ctx A) : flat (embed x) = x := by
  apply ctx_eq
  intro p
  constructor
  · rintro ⟨l,⟨a,h,rfl⟩,m⟩
    exact List.mem_singleton.mp m ▸ h
  · exact fun h => ⟨[p],⟨p,h,rfl⟩, List.mem_singleton.mpr rfl⟩

theorem expand (B : Rule A) (z : Ctx (List A)) (x : Ctx A) :
    bundled B (plus z (embed x)) ↔ B (plus (flat z) x) := by
  change B (flat (plus z (embed x))) ↔ _
  apply Iff.of_eq
  apply congrArg B
  apply ctx_eq
  intro p
  have h : flat (plus z (embed x)) p ↔ flat z p ∨ flat (embed x) p := by
    simp only [flat,plus,or_and_right,exists_or]
  rwa [retract] at h

theorem atom (p : A) : embed (one p) = one [p] := by
  apply ctx_eq
  intro a
  simp [embed,one]

theorem conservative (B : Rule A) (x : Ctx A) (ys : List A) :
    Entails (bundled B) (embed x) (ys.map fun p => [p]) ↔ Entails B x ys := by
  constructor
  · intro h z hit
    have hx := (expand B (embed z) x).mp (h (embed z) (by
      intro l hl
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      rw [← atom,expand,retract]
      exact hit p hp))
    rwa [retract] at hx
  · intro h z hit
    apply (expand B z x).mpr
    apply h
    intro p hp
    rw [← expand B z (one p),atom]
    exact hit [p] (List.mem_map.mpr ⟨p,hp,rfl⟩)

def fake : Rule (List Claim) := fun z =>
  bundled clashes z ∨ (z [red,berry] ∧ z [red,unripe] ∧ z [unripe])

theorem old (x : Ctx Claim) : fake (embed x) ↔ clashes x := by
  change (clashes (flat (embed x)) ∨ _) ↔ _
  rw [retract]
  simp [embed]

theorem single_compound (x : Ctx Claim) (l : List Claim) :
    fake (plus (one l) (embed x)) ↔ clashes (plus (listed l) x) := by
  rw [fake,expand]
  have eq : flat (one l) = listed l := ctx_eq fun p => by simp [flat,one,listed]
  rw [eq]
  have impossible : ¬ (plus (one l) (embed x) [red,berry] ∧
      plus (one l) (embed x) [red,unripe]) := by
    simp [plus,one,embed]
    grind
  exact ⟨fun h => h.elim id (fun b => False.elim (impossible ⟨b.1,b.2.1⟩)), Or.inl⟩

theorem lost :
    Entails (bundled clashes) (embed (pair berry red)) [[unripe]] ∧
    ¬ Entails fake (embed (pair berry red)) [[unripe]] ∧
    fake (pair [red,ripe] [berry]) := by
  refine ⟨(conservative clashes _ [unripe]).mpr fruit_inference.2.1,?_,
    Or.inl ((bundled_pair _ _ _).mpr (by simp [clashes, listed]))⟩
  intro h
  have bad := (singleton _ _ _).mp h (pair [red,berry] [red,unripe])
    (Or.inr ⟨Or.inl (Or.inl rfl),Or.inl (Or.inr rfl),Or.inr rfl⟩)
  rcases bad with bad | bad
  · rw [expand] at bad
    simp [clashes, plus, flat, one, pair, or_and_right, exists_or] at bad
  · simp [plus, one, embed, pair] at bad
end Boundary

/-!
## Related arguments

When can truth at every maximal coherent world replace Brandom’s test against all incompatible
challenges?
-/

namespace Exchange

open Reconstruction

variable {A : Type} {B : Rule A}

def World (B : Rule A) (W : Ctx A) :=
  ¬B W ∧ ∀ p, ¬B (plus W (one p)) → W p

def Reaches (B : Rule A) (X : Ctx A) :=
  ∃ W, World B W ∧ sub X W

def Everywhere (B : Rule A) (X : Ctx A) (V : List A) :=
  ∀ W, World B W → sub X W → ∃ p ∈ V, W p

def Complete (B : Rule A) := ∀ X, ¬B X → Reaches B X
def Enough (B : Rule A) := ∀ X, ¬B X → ∀ p, B (plus X (one p)) → Reaches B X

theorem maximal (up : Persists B) (W : Ctx A) :
    World B W ↔ ¬B W ∧ ∀ V, sub W V → ¬B V → sub V W := by
  constructor
  · rintro ⟨c,m⟩
    refine ⟨c,fun V s v p hp => m p (fun clash => v (up ?_ clash))⟩
    rintro x (h|h)
    · exact s _ h
    · exact (show x = p from h).symm ▸ hp
  · rintro ⟨c,m⟩
    exact ⟨c,fun p h => m _ (fun _ x => .inl x) h p (.inr rfl)⟩

theorem forward (up : Persists B) (X : Ctx A) (V : List A)
    (e : Entails B X V) : Everywhere B X V := by
  intro W m subX
  obtain ⟨p,hp,t⟩ := (coherent_test up X V).mp e W subX m.1
  exact ⟨p,hp,m.2 _ t⟩

theorem back (up : Persists B) (X : Ctx A) (V : List A)
    (lift : ∀ Z, ¬B Z → (∀ p ∈ V, B (plus Z (one p))) → Reaches B Z)
    (h : Everywhere B X V) : Entails B X V := by
  intro Z clash
  apply Classical.byContradiction
  intro good
  have each : ∀ p ∈ V, B (plus (plus Z X) (one p)) :=
    fun p hp => up (fun _ x => Or.imp .inl id x) (clash p hp)
  obtain ⟨W,m,s⟩ := lift (plus Z X) good each
  obtain ⟨p,hp,w⟩ := h W m (fun a x => s a (.inr x))
  apply m.1
  apply up _ (each p hp)
  rintro x (r|r)
  · exact s x r
  · exact (show x = p from r).symm ▸ w

theorem all_lists (up : Persists B) :
    (∀ X V, Entails B X V ↔ Everywhere B X V) ↔ Complete B := by
  constructor
  · intro agree X good
    apply Classical.byContradiction
    intro no
    exact good ((empty_out up X).mp ((agree X []).mpr
      (fun W m s => (no ⟨W,m,s⟩).elim)))
  · exact fun c X V => ⟨forward up X V,back up X V (fun Z g _ => c Z g)⟩

theorem one_claim (up : Persists B) :
    (∀ X p, Entails B X [p] ↔ Everywhere B X [p]) ↔ Enough B := by
  constructor
  · intro agree X good p clash
    apply Classical.byContradiction
    intro no
    have e := (agree X p).mpr (fun W m s => (no ⟨W,m,s⟩).elim)
    have h := (Reconstruction.singleton B X p).mp e X clash
    rw [with_self] at h
    exact good h
  · exact fun c X p => ⟨forward up X [p],back up X [p]
      (fun Z g h => c Z g p (h p (by simp)))⟩

theorem nonempty_lists (up : Persists B) :
    (∀ X p V, Entails B X (p::V) ↔ Everywhere B X (p::V)) ↔ Enough B := by
  constructor
  · exact fun h => (one_claim up).mp (fun X p => h X p [])
  · exact fun c X p V => ⟨forward up X _,back up X _
      (fun Z g h => c Z g p (h p (by simp)))⟩

theorem impossible_atom (up : Persists B) (p : A) (bad : B (one p)) :
    Enough B ↔ Complete B :=
  ⟨fun h X g => h X g p (up (fun _ x => .inr x) bad),fun h X g _ _ => h X g⟩

def far (X : Ctx Nat) := ∀ n, ∃ m, n < m ∧ X m
def conflict (extra : Prop) (X : Ctx Nat) := X 0 ∧ (far X ∨ extra ∧ X 1)
def positives (n : Nat) := 0 < n

theorem grows (e : Prop) : Persists (conflict e) := by
  rintro X Y s ⟨h,g|⟨b,a⟩⟩
  · refine ⟨s _ h,.inl ?_⟩
    intro n
    obtain ⟨m,hm,p⟩ := g n
    exact ⟨m,hm,s _ p⟩
  · exact ⟨s _ h,.inr ⟨b,s _ a⟩⟩

theorem witness (e : Prop) : World (conflict e) positives := by
  refine ⟨fun h => (Nat.lt_irrefl _) h.1,?_⟩
  intro p good
  cases p with
  | zero =>
    exact (good ⟨.inr rfl,.inl (fun n => ⟨n+1,by omega,.inl (by unfold positives; omega)⟩)⟩).elim
  | succ n => exact Nat.zero_lt_succ _

theorem finite_change (X : Ctx Nat) (p : Nat)
    (h : far (plus X (one p))) : far X := by
  intro n
  obtain ⟨m,hm,a|a⟩ := h (n+p)
  · exact ⟨m,by omega,a⟩
  · unfold one at a
    omega

theorem excluded_zero (e : Prop) : ¬Reaches (conflict e) (one 0) := by
  rintro ⟨W,m,s⟩
  have z := s 0 rfl
  apply m.1
  refine ⟨z,.inl ?_⟩
  intro n
  refine ⟨n+2,by omega,m.2 _ ?_⟩
  rintro ⟨_,b|⟨a,t⟩⟩
  · exact m.1 ⟨z,.inl (finite_change _ _ b)⟩
  · rcases t with t|t
    · exact m.1 ⟨z,.inr ⟨a,t⟩⟩
    · unfold one at t
      omega

theorem quiet (e : Prop) : ¬conflict e (one 0) := by
  rintro ⟨_,b|⟨_,a⟩⟩
  · obtain ⟨m,h,t⟩ := b 0
    unfold one at t
    omega
  · exact Nat.one_ne_zero a

theorem blind : Enough (conflict False) ∧ ¬Complete (conflict False) := by
  refine ⟨?_,fun h => excluded_zero False (h _ (quiet _))⟩
  rintro X g p ⟨_,b|⟨fail,_⟩⟩
  · refine ⟨positives,witness _,?_⟩
    rintro (_|n) h
    · exact (g ⟨h,.inl (finite_change _ _ b)⟩).elim
    · exact Nat.zero_lt_succ _
  · exact fail.elim

theorem extra :
    Everywhere (conflict True) (one 0) [1] ∧
    ¬Entails (conflict True) (one 0) [1] := by
  refine ⟨fun W h s => (excluded_zero _ ⟨W,h,s⟩).elim,?_⟩
  intro h
  have b := (Reconstruction.singleton _ _ _).mp h (one 0)
    ⟨.inl rfl,.inr ⟨trivial,.inr rfl⟩⟩
  rw [with_self] at b
  exact quiet _ b

theorem extend_list (up : Persists B) (L : List A) (X : Ctx A) (good : ¬B X) :
    ∃ W, sub X W ∧ ¬B W ∧ ∀ p ∈ L, ¬B (plus W (one p)) → W p := by
  induction L generalizing X with
  | nil => exact ⟨X,fun _ h => h,good,by simp⟩
  | cons p L ih =>
    by_cases c : B (plus X (one p))
    · obtain ⟨W,s,m,k⟩ := ih X good
      refine ⟨W,s,m,?_⟩
      intro q h a
      rcases List.mem_cons.mp h with rfl|t
      · exact (a (up (fun _ y => y.imp (s _) id) c)).elim
      · exact k q t a
    · obtain ⟨W,s,m,k⟩ := ih _ c
      refine ⟨W,fun x h => s x (.inl h),m,?_⟩
      intro q h a
      rcases List.mem_cons.mp h with rfl|t
      · exact s q (.inr rfl)
      · exact k q t a

open Claim

theorem finite_base {C : Rule Claim} (up : Persists C) : Complete C := by
  intro X c
  obtain ⟨W,s,m,k⟩ := extend_list up [cat,mammal,reptile,dog,berry,red,ripe,unripe] X c
  exact ⟨W,⟨m,fun p => k p (by cases p <;> simp)⟩,s⟩

theorem berry_test :
    Reaches clashes (pair berry red) ∧
    Everywhere clashes (pair berry red) [unripe] ∧
    ¬Everywhere (binary clashes) (pair berry red) [unripe] ∧
    Everywhere (binary clashes) nilC [berry] ∧
    ¬Everywhere clashes nilC [berry] :=
  ⟨finite_base keeps_clashes _ fruit_inference.1,
    forward keeps_clashes _ _ fruit_inference.2.1,
    fun h => fruit_inference.2.2 (((all_lists (binary_persists clashes)).mpr
      (finite_base (binary_persists clashes)) _ _).mpr h),
    forward (binary_persists clashes) _ _ false_positive.1,
    fun h => false_positive.2 (((all_lists keeps_clashes).mpr (finite_base keeps_clashes) _ _).mpr h)⟩

theorem partial_state :
    ¬clashes (pair berry red) ∧
    ¬pair berry red unripe ∧ Entails clashes (pair berry red) [unripe] :=
  ⟨fruit_inference.1,by simp [pair,plus,one],fruit_inference.2.1⟩

end Exchange

end Philosophy.Arguments.Incompatibility
end
