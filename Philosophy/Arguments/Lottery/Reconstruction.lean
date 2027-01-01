module

public import Std

/-!
# Kyburg — The lottery paradox

If I accept a loss for each ticket separately, must I accept that all tickets will lose?
-/

@[expose] public section
namespace Philosophy.Arguments.Lottery

namespace Reconstruction
variable {W T : Type}
abbrev Event (U : Type) := U → Prop
abbrev Policy (U : Type) := Event U → Prop
def neg (p : Event W) : Event W := fun x => ¬p x
def yes (_ : W) : Prop := True
def combine (A : Policy W) : Prop := ∀ p q, A p → A q → A (fun w => p w ∧ q w)
def deduce (A : Policy W) : Prop := ∀ p q, A p → (∀ w, p w → q w) → A q
def consistent (A : Policy W) : Prop := ∀ p, A p → ∃ w, p w

-- Kyburg, Conjunctivitis, theorem 1. Use a nonempty finite list of premises.
def consequences (A : Policy W) : Prop :=
  ∀ (ps : List (Event W)) (q : Event W), ps ≠ [] → (∀ p ∈ ps, A p) →
    (∀ w, (∀ p ∈ ps, p w) → q w) → A q

theorem deduction_iff (A : Policy W) : consequences A ↔ combine A ∧ deduce A := by
  constructor
  · intro h
    constructor
    · intro p q hp hq
      apply h [p,q] _ (by simp)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hp
        · rw [List.mem_singleton.mp hr]
          exact hq
      · exact fun _ h => ⟨h p (by simp),h q (by simp)⟩
    · intro p q hp pq
      exact h [p] q (by simp) (by simpa using hp) fun w all => pq w (all p (by simp))
  · rintro ⟨join,weak⟩ ps q nonempty each entails
    cases ps with
    | nil => contradiction
    | cons first rest =>
      have all (tail : List (Event W)) (ok : ∀ p ∈ tail, A p) :
          A (fun w => ∀ p ∈ tail, p w) := by
        induction tail with
        | nil => exact weak _ _ (each first (by simp)) (by simp)
        | cons p tail ih =>
          have h := join _ _ (ok p (by simp)) (ih fun r hr => ok r (List.mem_cons_of_mem _ hr))
          apply weak _ _ h
          intro w row r mem
          rcases List.mem_cons.mp mem with rfl | inTail
          · exact row.1
          · exact row.2 _ inTail
      exact weak _ _ (all _ each) entails

-- The lottery description can be contingent. Its consequence supplies a winner.
def someWin (wins : T → W → Prop) (ts : List T) : Event W :=
  fun w => ∃ i ∈ ts, wins i w
def allLose (wins : T → W → Prop) (ts : List T) : Event W :=
  fun w => ∀ i ∈ ts, ¬wins i w

theorem accumulate {A : Policy W} (join : combine A) (weak : deduce A)
    (top : A yes) (wins : T → W → Prop) (ts : List T)
    (single : ∀ i ∈ ts, A (neg (wins i))) : A (allLose wins ts) := by
  induction ts with
  | nil => exact weak _ _ top (by simp [allLose])
  | cons i is ih =>
    have rest := ih fun j hj => single j (List.mem_cons_of_mem _ hj)
    apply weak _ _ (join _ _ (single i (by simp)) rest)
    intro w h j hj
    rcases List.mem_cons.mp hj with rfl | hmem
    · exact h.1
    · exact h.2 j hmem

theorem kyburg {A : Policy W} (weak : deduce A) (safe : consistent A)
    (wins : T → W → Prop) (ts : List T) (fair : Event W)
    (law : A fair) (draw : ∀ w, fair w → someWin wins ts w)
    (single : ∀ i ∈ ts, A (neg (wins i))) : ¬combine A := by
  intro join
  have winner := weak _ _ law draw
  have top : A yes := weak _ _ law (fun _ _ => trivial)
  have none := accumulate join weak top wins ts single
  obtain ⟨w,⟨i,mem,win⟩,loss⟩ := safe _ (join _ _ winner none)
  exact loss i mem win

-- From here on, a world is the winning ticket. Only outcomes in xs count.
def closed (xs : List T) (A : Policy T) : Prop :=
  ∀ p q, A p → (∀ x ∈ xs, p x → q x) → A q
def safeOn (xs : List T) (A : Policy T) : Prop :=
  ∀ p, A p → ∃ x ∈ xs, p x
def lose (x : T) : Event T := fun y => y ≠ x
def core (A : Policy T) : Event T := fun x => ¬A (lose x)
def covers (xs : List T) (H : Event T) : Policy T :=
  fun p => ∀ x ∈ xs, H x → p x

variable {xs : List T} {A : Policy T}

theorem keeps_core (weak : closed xs A) {p : Event T} (h : A p) : covers xs (core A) p := by
  intro x mem live
  apply Classical.byContradiction
  intro bad
  exact live (weak _ _ h fun y _ hy e => bad (e ▸ hy))

theorem finite_core (top : A yes) (join : combine A) (ts : List T) :
    ∃ p, A p ∧ ∀ i ∈ ts, p i → core A i := by
  induction ts with
  | nil => exact ⟨yes,top,by simp⟩
  | cons i is ih =>
    obtain ⟨p,h,rest⟩ := ih
    by_cases accepted : A (lose i)
    · refine ⟨_,join _ _ h accepted,?_⟩
      intro x mem hp
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (hp.2 rfl).elim
      · exact rest _ mem hp.1
    · refine ⟨p,h,?_⟩
      intro x mem hp
      rcases List.mem_cons.mp mem with rfl | mem
      · exact accepted
      · exact rest _ mem hp

theorem core_iff (weak : closed xs A) (top : A yes) :
    combine A ↔ A (core A) := by
  constructor
  · intro join
    obtain ⟨p,h,sub⟩ := finite_core top join xs
    exact weak _ _ h sub
  · intro h p q hp hq
    exact weak _ _ h fun x hx live => ⟨keeps_core weak hp x hx live,keeps_core weak hq x hx live⟩

theorem symmetry_repair (weak : closed xs A) (top : A yes) (safe : safeOn xs A)
    (join : combine A) (symmetric : ∀ i ∈ xs, ∀ j ∈ xs, A (lose i) → A (lose j))
    (p : Event T) : A p ↔ ∀ i ∈ xs, p i := by
  obtain ⟨j,hj,live⟩ := safe _ ((core_iff weak top).mp join)
  exact ⟨fun h i hi => keeps_core weak h i hi (fun bad => live (symmetric i hi j hj bad)),
    fun h => weak _ _ top (fun i hi _ => h i hi)⟩

-- A finite probability distribution in integer units. Budget b permits at most b
-- units of probability mass outside an accepted event.
open Classical in
noncomputable def mass (w : T → Nat) (ts : List T) (p : Event T) : Nat :=
  (ts.map (fun x => if p x then w x else 0)).sum
def accepts (w : T → Nat) (ts : List T) (b : Nat) : Policy T :=
  fun p => mass w ts (neg p) ≤ b
def heavy (w : T → Nat) (b : Nat) : Event T := fun x => b < w x
variable {w : T → Nat} {b : Nat}

theorem mass_mono {p q : Event T} (sub : ∀ x ∈ xs, p x → q x) :
    mass w xs p ≤ mass w xs q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x ys ih =>
    simp only [mass,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (ih (fun y hy => sub y (List.mem_cons_of_mem _ hy)))
    split
    · rename_i hx
      simp [sub x (by simp) hx]
    · exact Nat.zero_le _

theorem mass_eq {p q : Event T} (same : ∀ x ∈ xs, p x ↔ q x) :
    mass w xs p = mass w xs q :=
  Nat.le_antisymm (mass_mono fun x hx => (same x hx).mp) (mass_mono fun x hx => (same x hx).mpr)

theorem mass_zero {p : Event T} (none : ∀ x ∈ xs, ¬p x) : mass w xs p = 0 := by
  induction xs with
  | nil => rfl
  | cons x ys ih =>
    have z := ih (fun y hy => none y (List.mem_cons_of_mem _ hy))
    simp only [mass,List.map_cons,List.sum_cons] at z ⊢
    simp [none x (by simp),z]

theorem mass_point (unique : xs.Nodup) {x : T} (mem : x ∈ xs) :
    mass w xs (fun y => y = x) = w x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | member
    · have z : mass w ys (fun t => t = x) = 0 :=
        mass_zero fun _ hi eq => out (eq ▸ hi)
      simp only [mass,List.map_cons,List.sum_cons] at z ⊢
      simp [z]
    · have diff : y ≠ x := fun eq => out (eq.symm ▸ member)
      have one := ih nd member
      simp only [mass,List.map_cons,List.sum_cons] at one ⊢
      simp [diff,one]

theorem probability_closed : closed xs (accepts w xs b) := by
  intro p q hp sub
  exact Nat.le_trans (mass_mono (p := neg q) (q := neg p)
    fun x hx nq py => nq (sub x hx py)) hp

theorem probability_top : accepts w xs b yes := by
  unfold accepts
  rw [mass_zero (fun _ _ h => h trivial)]
  exact Nat.zero_le _

theorem probability_safe (positive : b < mass w xs yes) : safeOn xs (accepts w xs b) := by
  intro p hp
  apply Classical.byContradiction
  intro empty
  exact Nat.not_le_of_gt positive (Nat.le_trans (mass_mono (p := yes) (q := neg p)
    fun x hx _ px => empty ⟨x,hx,px⟩) hp)

theorem one_loss (unique : xs.Nodup) {x : T} (mem : x ∈ xs) :
    accepts w xs b (lose x) ↔ w x ≤ b := by
  have e : neg (lose x) = (fun y => y = x) := by funext y; simp [neg,lose]
  unfold accepts
  rw [e,mass_point unique mem]

theorem weighted_criterion (unique : xs.Nodup) :
    combine (accepts w xs b) ↔ accepts w xs b (heavy w b) := by
  rw [core_iff probability_closed probability_top]
  have same : ∀ x ∈ xs, core (accepts w xs b) x ↔ heavy w b x := by
    intro x hx
    simp [core,heavy,one_loss unique hx]
  exact ⟨fun h => probability_closed _ _ h fun x hx => (same x hx).mp,
    fun h => probability_closed _ _ h fun x hx => (same x hx).mpr⟩

theorem uniform_mass (ts : List T) : mass (fun _ => 1) ts yes = ts.length := by
  induction ts with
  | nil => rfl
  | cons x ys ih =>
    simp only [mass,List.map_cons,List.sum_cons] at ih ⊢
    simp [yes] at ih ⊢
    omega

theorem fair_cutoff (unique : xs.Nodup) (positive : b < xs.length) :
    combine (accepts (fun _ => 1) xs b) ↔ b = 0 := by
  rw [weighted_criterion unique]
  constructor
  · intro acc
    have safe : safeOn xs (accepts (fun _ => 1) xs b) :=
      probability_safe (by rw [uniform_mass]; exact positive)
    obtain ⟨x,_,hx⟩ := safe _ acc
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)
  · rintro rfl
    exact probability_closed _ _ probability_top fun _ _ _ => Nat.zero_lt_one

-- Strictly above a/d with a uniform distribution. Work in natural numbers.
def strict (ts : List T) (a d : Nat) : Policy T := fun p =>
  ts.length * a < (ts.length - mass (fun _ => 1) ts (neg p)) * d

theorem strict_lottery (unique : xs.Nodup) {a d : Nat}
    (high : xs.length * a < (xs.length-1) * d) :
    closed xs (strict xs a d) ∧ safeOn xs (strict xs a d) ∧
    (∀ i ∈ xs, strict xs a d (lose i)) ∧ ¬combine (strict xs a d) := by
  have weak : closed xs (strict xs a d) := by
    intro p q hp sub
    have le : mass (fun _ => 1) xs (neg q) ≤ mass (fun _ => 1) xs (neg p) :=
      mass_mono fun i hi no hit => no (sub i hi hit)
    exact Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_right d (Nat.sub_le_sub_left le _))
  have safe : safeOn xs (strict xs a d) := by
    intro p hp
    apply Classical.byContradiction
    intro bad
    have e : mass (fun _ => 1) xs (neg p) = mass (fun _ => 1) xs yes :=
      mass_eq fun x hx => ⟨fun _ => trivial,fun _ hit => bad ⟨x,hx,hit⟩⟩
    unfold strict at hp
    simp [e,uniform_mass] at hp
  have top : strict xs a d yes := by
    unfold strict
    rw [mass_zero (fun _ _ h => h trivial),Nat.sub_zero]
    exact Nat.lt_of_lt_of_le high (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have single : ∀ i ∈ xs, strict xs a d (lose i) := by
    intro i mem
    have e : neg (lose i) = (fun y => y = i) := by funext y; simp [neg,lose]
    unfold strict
    rwa [e,mass_point unique mem]
  refine ⟨weak,safe,single,?_⟩
  intro join
  obtain ⟨i,mem,live⟩ := safe _ ((core_iff weak top).mp join)
  exact live (single i mem)

theorem million_tickets {ts : List Nat} (unique : ts.Nodup) (n : ts.length = 1000000) :
    (∀ i ∈ ts, strict ts 99 100 (lose i)) ∧ ¬combine (strict ts 99 100) := by
  exact (strict_lottery unique (show ts.length*99 < (ts.length-1)*100 by rw [n]; decide)).2.2

-- A fixed positive rational threshold a/d below 1 can be exceeded strictly
-- by every individual loss. Take d+1 tickets and compare by cross multiplication.
theorem any_threshold (a d : Nat) (positive : 0 < a) (below : a < d) :
    ∃ n : Nat, 1 < n ∧ n * a < (n-1) * d ∧
      (∀ i ∈ List.range n, strict (List.range n) a d (lose i)) ∧
      ¬combine (strict (List.range n) a d) := by
  have cut : (d+1) * a < (d+1-1) * d := by
    have h := Nat.mul_le_mul_left d below
    rw [Nat.mul_succ] at h
    rw [Nat.succ_sub_one,Nat.succ_mul]
    omega
  refine ⟨d+1,by omega,cut,?_⟩
  exact (strict_lottery (xs := List.range (d+1)) (a := a) (d := d)
    List.nodup_range (by rw [List.length_range]; exact cut)).2.2

-- Leitgeb's stability test on the listed outcomes with positive weights.
-- Compare masses directly so no division by the conditioning mass is needed.
def stable (wgt : T → Nat) (ts : List T) (H : Event T) : Prop :=
  ∀ E : Event T, (∃ x ∈ ts, H x ∧ E x) →
    mass wgt ts (fun y => E y ∧ ¬H y) < mass wgt ts (fun y => E y ∧ H y)

theorem stability_iff (unique : xs.Nodup) (H : Event T) :
    stable w xs H ↔ ∀ x ∈ xs, H x → mass w xs (neg H) < w x := by
  constructor
  · intro st x hx hit
    let E := fun y => y = x ∨ ¬H y
    have h := st E ⟨x,hx,hit,Or.inl rfl⟩
    have l : (fun y => E y ∧ ¬H y) = neg H := by
      funext y
      exact propext ⟨And.right,fun hn => ⟨Or.inr hn,hn⟩⟩
    have r : (fun y => E y ∧ H y) = (fun y => y = x) := by
      funext y
      apply propext
      exact ⟨fun h => h.1.resolve_right (fun nh => nh h.2),fun eq => ⟨Or.inl eq,eq.symm ▸ hit⟩⟩
    rwa [l,r,mass_point unique hx] at h
  · rintro point E ⟨x,hx,hit,inE⟩
    have small := point x hx hit
    rw [← mass_point (w := w) unique hx] at small
    exact Nat.lt_of_le_of_lt (mass_mono fun _ _ h => h.2) (Nat.lt_of_lt_of_le small
      (mass_mono fun _ _ eq => eq.symm ▸ And.intro inE hit))

theorem stable_repair (unique : xs.Nodup) {H : Event T} (st : stable w xs H) :
    accepts w xs (mass w xs (neg H)) = covers xs H := by
  funext p
  apply propext
  constructor
  · intro hp x hx h
    apply Classical.byContradiction
    intro np
    have loss : accepts w xs (mass w xs (neg H)) (lose x) :=
      probability_closed _ _ hp (fun _ _ py eq => np (eq ▸ py))
    exact Nat.not_le_of_gt ((stability_iff unique H).mp st x hx h) ((one_loss unique hx).mp loss)
  · intro h
    exact mass_mono (p := neg p) (q := neg H) fun x hx np hit => np (h x hx hit)

theorem closed_stable (unique : xs.Nodup) (ag : combine (accepts w xs b)) :
    stable w xs (heavy w b) := by
  apply (stability_iff unique _).mpr
  exact fun _ _ live => Nat.lt_of_le_of_lt ((weighted_criterion unique).mp ag) live

theorem stable_laws (unique : xs.Nodup) {H : Event T}
    (st : stable w xs H) (live : ∃ x ∈ xs, H x) :
    combine (accepts w xs (mass w xs (neg H))) ∧
    safeOn xs (accepts w xs (mass w xs (neg H))) := by
  rw [stable_repair unique st]
  obtain ⟨x,hx,hit⟩ := live
  exact ⟨fun _ _ hp hq i hi h => ⟨hp i hi h,hq i hi h⟩,
    fun _ hp => ⟨x,hx,hp x hx hit⟩⟩

-- An uneven lottery admits a closed policy that accepts a risky prediction.
def odds (x : Bool) : Nat := if x then 9 else 1

theorem uneven :
    combine (accepts odds [false,true] 1) ∧ safeOn [false,true] (accepts odds [false,true] 1) ∧
    accepts odds [false,true] 1 (lose false) ∧ ¬accepts odds [false,true] 1 (lose true) := by
  have nd : [false,true].Nodup := by decide
  have left : false ∈ [false,true] := by decide
  have right : true ∈ [false,true] := by decide
  have h : accepts odds [false,true] 1 (lose false) := (one_loss nd left).mpr (Nat.le_refl _)
  have H : heavy odds 1 = lose false := by
    funext x
    cases x <;> simp [heavy,odds,lose]
  have ag := (weighted_criterion (w := odds) (b := 1) nd).mpr (H.symm ▸ h)
  have total : mass odds [false,true] yes = 10 := by simp [mass,odds,yes]
  exact ⟨ag,probability_safe (by rw [total]; decide),h,fun bad =>
    (by decide : ¬ odds true ≤ 1) ((one_loss nd right).mp bad)⟩

end Reconstruction

end Philosophy.Arguments.Lottery
end
