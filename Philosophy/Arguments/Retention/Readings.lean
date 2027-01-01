module

public import Philosophy.Arguments.Retention.Reconstruction

/-!
# Husserl — Retention and the melody

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Retention

/-!
## Alternative premises

Can the present pitch and unordered past reveal a final rise when repetitions are allowed?
-/

namespace Alternatives
open Reconstruction
abbrev Song := Nat → Nat
def MonotoneRun (s : Song) (t : Nat) :=
  (∀ i j, i ≤ j → j ≤ t+1 → s i ≤ s j) ∨
  (∀ i j, i ≤ j → j ≤ t+1 → s j ≤ s i)
def Peak (s : Song) (t : Nat) := ∀ i, i ≤ t → s i < s (t+1)
def FreshRise (s : Song) (t : Nat) := s t < s (t+1) → Peak s t

theorem monotone_suffices (s : Song) (t : Nat) (h : MonotoneRun s t) : FreshRise s t := by
  intro rise i hi
  cases h with
  | inl up => exact Nat.lt_of_le_of_lt (up i t hi (by omega)) rise
  | inr down => exact False.elim (Nat.not_lt_of_ge (down t (t+1) (by omega) (Nat.le_refl _)) rise)

theorem report_test {s u : Song} {t : Nat} (h : Same pastPresent (t+1) s u) :
    Peak s t ↔ Peak u t := by
  have eq : s (t+1) = u (t+1) := by
    apply read_phase pastPresent (t+1) 0 _ s u h
    exact ⟨⟨Nat.zero_le _,trivial⟩,fun j _ mark => by simpa [pastPresent] using mark⟩
  obtain ⟨f,g,hf,hg⟩ := h
  have pair (i : Nat) (l : live pastPresent (t+1) i) :
      ((f i = 0) ↔ i = 0) ∧ u (t+1-f i) = s (t+1-i) := by
    obtain ⟨lf,_,stamp,p⟩ := hf i l
    rw [span_agreement _ _ _ lf.1, span_agreement _ _ _ l.1] at p
    exact ⟨by simpa [pastPresent] using stamp,p⟩
  constructor
  · intro peak j hj
    let k := t+1-j
    have hk : live pastPresent (t+1) k := ⟨by omega,trivial⟩
    obtain ⟨l,e⟩ := hg k hk
    obtain ⟨z,p⟩ := pair (g k) l
    rw [e] at z p
    have j' : t+1-k = j := by omega
    rw [j'] at p
    rw [p,← eq]
    exact peak _ (by omega)
  intro peak i hi
  have l : live pastPresent (t+1) (t+1-i) := ⟨by omega,trivial⟩
  obtain ⟨z,p⟩ := pair _ l
  rw [show t+1-(t+1-i) = i by omega] at p
  rw [← p,eq]
  exact peak _ (by omega)

theorem restricted_rise {s u : Song} {t : Nat} (hs : FreshRise s t) (hu : FreshRise u t)
    (h : Same pastPresent (t+1) s u) : s t < s (t+1) ↔ u t < u (t+1) :=
  ⟨fun r => (report_test h).mp (hs r) t (Nat.le_refl _), fun r => (report_test h).mpr (hu r) t (Nat.le_refl _)⟩

theorem reversal :
    ∃ s u : Song, Same pastPresent 2 s u ∧ s 0 < s 2 ∧ s 2 < s 1 ∧
      u 1 < u 2 ∧ u 2 < u 0 ∧ ¬ FreshRise u 1 :=
  ⟨realize 2 pattern, realize 2 (pattern ∘ exchange 1 2),
    swap_same pastPresent 2 1 2 ⟨by decide,trivial⟩ ⟨by decide,trivial⟩ rfl pattern,
    by decide, by decide, by decide, by decide,
    fun h => Nat.not_lt_of_ge (by decide) (h (by decide) 0 (by decide))⟩
theorem both_verdicts :
    (MonotoneRun id 1 ∧ id 1 < id 2) ∧
    (MonotoneRun (fun _ => 1) 1 ∧ ¬ ((1:Nat) < 1)) ∧
    (∃ s, FreshRise s 1 ∧ ¬ MonotoneRun s 1 ∧ s 1 < s 2) := by
  let s : Song := fun i => if i = 0 then 1 else if i = 1 then 0 else 2
  refine ⟨⟨Or.inl (fun _ _ h _ => h), by decide⟩,
    ⟨Or.inl (fun _ _ _ _ => Nat.le_refl _), Nat.lt_irrefl _⟩,s,?_,?_,by decide +revert⟩
  · intro _ i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> decide +revert
  rintro (up | down)
  · exact Nat.not_succ_le_zero 0 (up 0 1 (by decide) (by decide))
  exact Nat.not_succ_le_zero 1 (down 1 2 (by decide) (by decide))

end Alternatives

/-!
## Boundary case

Can a report of the melody determine how its contents recede, even if the music stops?
-/

namespace Boundary
open Reconstruction
variable {P A : Type}

def updates (P : Type) (c : Channel A) :=
  ∀ (t : Nat) (s u : Nat → P), Same c t s u → s (t+1) = u (t+1) → Same c (t+1) s u

def law (c : Channel A) :=
  (∀ i, c.keeps (i+1) → c.keeps i) ∧
  (∀ i j, c.keeps i → c.keeps j → c.mark i = c.mark j →
     c.keeps (i+1) → c.keeps (j+1) ∧ c.mark (i+1) = c.mark (j+1))

def lift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

theorem sufficient (c : Channel A) (ok : law c) : updates P c := by
  rintro t s u ⟨f,g,front,back⟩ fresh
  refine ⟨lift f,lift g,?_,?_⟩
  · rintro (_|i) h
    · exact ⟨h,rfl,rfl,fresh.symm⟩
    have k := ok.1 _ h.2
    obtain ⟨liveF,ret,mark,note⟩ := front i ⟨Nat.le_of_succ_le_succ h.1,k⟩
    obtain ⟨keep,eq⟩ := ok.2 _ _ k liveF.2 mark.symm h.2
    exact ⟨⟨Nat.succ_le_succ liveF.1,keep⟩,congrArg Nat.succ ret,eq.symm,note⟩
  rintro (_|i) h
  · exact ⟨h,rfl⟩
  have k := ok.1 _ h.2
  obtain ⟨liveG,ret⟩ := back i ⟨Nat.le_of_succ_le_succ h.1,k⟩
  have mark := (front _ liveG).2.2.1
  rw [ret] at mark
  exact ⟨⟨Nat.succ_le_succ liveG.1,(ok.2 _ _ k liveG.2 mark h.2).1⟩,congrArg Nat.succ ret⟩

def pulse (lo hi : P) (when : Nat) (k : Nat) := if k = when then hi else lo

theorem test (lo hi : P) (ne : lo ≠ hi) (c : Channel A)
    (t i j : Nat) (a : i ≤ t) (b : j ≤ t) (f : c.keeps i)
    (same : Same c t (pulse lo hi (t-i)) (pulse lo hi (t-j))) :
    c.keeps j ∧ c.mark i = c.mark j := by
  obtain ⟨g,_,front,_⟩ := same
  obtain ⟨k,_,mark,note⟩ := front i ⟨a,f⟩
  rw [span_agreement _ _ _ k.1,span_agreement _ _ _ a] at note
  simp [spanRead,pulse] at note
  have eq : g i = j := by
    by_cases h : t-g i = t-j
    · have := k.1
      omega
    simp [h,ne] at note
  rw [← eq]
  exact ⟨k.2,mark.symm⟩

theorem tie (lo hi : P) (c : Channel A) (t i j : Nat)
    (a : live c t i) (b : live c t j) (m : c.mark i = c.mark j) :
    Same c t (pulse lo hi (t-i)) (pulse lo hi (t-j)) := by
  have aux (k) (hk : live c t k) :
      live c t (exchange i j k) ∧ c.mark (exchange i j k) = c.mark k := by
    unfold exchange
    split
    · subst k; exact ⟨b,m.symm⟩
    split
    · subst k; exact ⟨a,m⟩
    exact ⟨hk,rfl⟩
  refine ⟨exchange i j,exchange i j,?_,fun k h => ⟨(aux k h).1,inverse i j k⟩⟩
  intro k hk
  obtain ⟨ek,em⟩ := aux k hk
  refine ⟨ek,inverse i j k,em,?_⟩
  rw [span_agreement _ _ _ ek.1,span_agreement _ _ _ hk.1]
  have le := hk.1
  have ia := a.1
  have ja := b.1
  unfold spanRead pulse exchange
  grind

theorem criterion (lo hi : P) (ne : lo ≠ hi) (c : Channel A) :
    updates P c ↔ law c := by
  refine ⟨?_,sufficient c⟩
  intro step
  constructor
  · intro i k
    apply Classical.byContradiction
    intro no
    have same : Same c i (pulse lo hi 0) (fun _ => lo) := by
      refine ⟨id,id,?_,fun _ h => ⟨h,rfl⟩⟩
      intro j h
      refine ⟨h,rfl,rfl,?_⟩
      have jlt := Nat.lt_of_le_of_ne h.1 (show j ≠ i by rintro rfl; exact no h.2)
      change retained _ i j = _
      rw [span_agreement _ _ _ h.1,span_agreement _ _ _ h.1]
      simp [spanRead,pulse,show i-j ≠ 0 by omega]
    obtain ⟨_,_,f,_⟩ := step i _ _ same (by simp [pulse])
    obtain ⟨keep,_,_,p⟩ := f (i+1) ⟨Nat.le_refl _,k⟩
    rw [span_agreement _ _ _ keep.1,span_agreement _ _ _ (Nat.le_refl _)] at p
    exact ne (by simpa [spanRead,pulse] using p)
  intro i j a b m k
  let t := i+j
  have ai : i ≤ t := by omega
  have aj : j ≤ t := by omega
  have h := tie lo hi c t i j ⟨ai,a⟩ ⟨aj,b⟩ m
  have h' := step t _ _ h (by simp [pulse,show t+1 ≠ t-i by omega,show t+1 ≠ t-j by omega])
  exact test lo hi ne c (t+1) (i+1) (j+1) (by omega) (by omega) k (by simpa using h')

def window (c : Channel A) (k : Nat) := ∀ i, c.keeps i ↔ i < k

theorem distinct (c : Channel A) (k : Nat) (ends : window c k) :
    law c ↔ ∀ i j, i < k → j < k → c.mark i = c.mark j → i = j := by
  constructor
  · intro ok
    have strict (i j : Nat) (earlier : i < j) (within : j < k) (m : c.mark i = c.mark j) :
        False := by
      have continueMarks (n : Nat) (left : i+n < k) :
          j+n < k ∧ c.mark (i+n) = c.mark (j+n) := by
        induction n with
        | zero => exact ⟨within,m⟩
        | succ n ih =>
          obtain ⟨r,e⟩ := ih (by omega)
          obtain ⟨r',e'⟩ := ok.2 _ _ ((ends _).mpr (by omega))
            ((ends _).mpr r) e ((ends _).mpr left)
          exact ⟨(ends _).mp r',e'⟩
      have := (continueMarks (k-j) (by omega)).1
      omega
    intro i j a b m
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · exact (strict i j lt b m).elim
    · exact eq
    exact (strict j i gt a m.symm).elim
  intro one
  constructor
  · intro i h
    exact (ends _).mpr (Nat.lt_of_succ_lt ((ends _).mp h))
  intro i j a b m l
  have eq := one i j ((ends i).mp a) ((ends j).mp b) m
  subst j
  exact ⟨l,rfl⟩

theorem finite_field (lo hi : P) (ne : lo ≠ hi) (c : Channel A)
    (k : Nat) (ends : window c (k+1)) :
    updates P c ↔ Resolves P c k := by
  rw [criterion lo hi ne, distinct c _ ends, order_iff lo hi ne]
  exact ⟨fun h => ⟨fun i a => (ends i).mpr (by omega),
    fun i j a b => h i j (by omega) (by omega)⟩,
    fun h i j a b => h.2 i j (by omega) (by omega)⟩

def looping (k : Nat) : Channel Nat :=
  ⟨fun _ => True, fun i => if i < k then i else k + i % 2⟩

def level (k : Nat) : Channel Nat :=
  ⟨fun _ => True, fun i => min i k⟩

def recedes (c : Channel Nat) := ∀ i, c.keeps (i+1) → c.mark i ≤ c.mark (i+1)
def direction (c : Channel Nat) :=
  ∀ t, 1 ≤ t → ∀ s u : Nat → Nat, Same c t s u →
    (s (t-1) < s t ↔ u (t-1) < u t)

theorem two_updates (k : Nat) :
    updates P (looping k) ∧ updates P (level k) ∧
    ¬ recedes (looping k) ∧ recedes (level k) := by
  refine ⟨sufficient _ ?_,sufficient _ ?_,?_,?_⟩
  · refine ⟨fun _ _ => trivial,?_⟩
    intro i j _ _ m _
    refine ⟨trivial,?_⟩
    simp only [looping] at m ⊢
    split at m <;> split at m <;> split <;> split <;> omega
  · refine ⟨fun _ _ => trivial,?_⟩
    intro i j _ _ m _
    refine ⟨trivial,?_⟩
    simp only [level] at m ⊢
    omega
  · intro recede
    have := recede (2*k+1) trivial
    simp only [looping] at this
    split at this <;> split at this <;> omega
  intro i _
  simp only [level]
  omega

theorem earlier_swap :
    ∃ s u, Same (looping 1) 3 s u ∧
    (s 0,s 1,s 2,s 3) = (0,2,2,1) ∧ (u 0,u 1,u 2,u 3) = (2,2,0,1) ∧
    s 3 < s 2 ∧ u 2 < u 3 := by
  let v := fun i => if i = 3 then 0 else if i = 0 then 1 else 2
  refine ⟨_,_,swap_same (looping 1) 3 1 3 ⟨by decide,trivial⟩
    ⟨by decide,trivial⟩ rfl v,rfl,rfl,?_,?_⟩ <;> decide +revert

theorem local_task (c : Channel Nat)
    (young : ∀ i j, i < 2 → c.keeps j → c.mark i = c.mark j → i = j)
    (seen : ∀ i, i < 2 → c.keeps i) : direction c := by
  intro t pos s u h
  have r (i) (a : i < 2) : Recovers Nat c t i :=
    read_phase c t i ⟨⟨by omega,seen i a⟩,fun j liveJ eq => (young i j a liveJ.2 eq.symm).symm⟩
  rw [r 1 (by decide) s u h,show s t = u t from r 0 (by decide) s u h]

theorem last_step :
    ¬ direction (looping 1) ∧ direction (looping 2) ∧ direction (level 2) ∧
    ¬ Resolves Nat (looping 2) 4 ∧ ¬ Resolves Nat (level 2) 3 := by
  refine ⟨?_,local_task _ ?_ (fun _ _ => trivial),local_task _ ?_ (fun _ _ => trivial),?_,?_⟩
  · obtain ⟨s,u,h,_,_,lt,gt⟩ := earlier_swap
    intro good
    exact Nat.lt_asymm lt ((good 3 (by decide) s u h).mpr gt)
  · intro i j a _ m
    simp only [looping,ite_eq_left a] at m
    split at m <;> omega
  · intro i j a _ m
    simp only [level] at m
    omega
  · intro h
    exact (show 2 ≠ 4 by decide)
      (((order_iff 0 1 (by decide) _ _).mp h).2 2 4 (by decide) (by decide) rfl)
  intro h
  exact (show 2 ≠ 3 by decide)
    (((order_iff 0 1 (by decide) _ _).mp h).2 2 3 (by decide) (by decide) rfl)

theorem strict_bound (c : Channel Nat) (ok : law c)
    (bound : Nat) (cap : ∀ i, c.keeps i → c.mark i ≤ bound)
    (moves : ∀ i, c.keeps (i+1) → c.mark i < c.mark (i+1)) :
    ∀ i, c.keeps i → i ≤ bound := by
  have lower (i) (h : c.keeps i) : i ≤ c.mark i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (ok.1 _ h)) (moves _ h))
  exact fun i h => Nat.le_trans (lower i h) (cap i h)

def shortBag (k : Nat) : Channel Nat :=
  ⟨fun i => i < k, fun i => min i 1⟩

theorem fades :
    (∀ k, updates Nat (shortBag k) ↔ k ≤ 2) ∧ direction (shortBag 2) ∧
    updates Nat pastPresent := by
  refine ⟨?_,local_task _ ?_ (by intro i h; exact h),?_⟩
  · intro k
    rw [criterion 0 1 (by decide),distinct _ k (by intro i; rfl)]
    constructor
    · intro h
      by_cases small : k ≤ 2
      · exact small
      exact False.elim ((show 1 ≠ 2 by decide) (h 1 2 (by omega) (by omega) rfl))
    intro small i j a b m
    simp only [shortBag] at m
    omega
  · intro i j a b m
    simp only [shortBag] at m b
    omega
  apply sufficient
  refine ⟨fun _ _ => trivial,?_⟩
  intro i j _ _ _ _
  exact ⟨trivial,by simp [pastPresent]⟩

theorem counterturn :
    ∃ s u, (s 0,s 1,s 2,s 3) = (3,0,2,1) ∧ (u 0,u 1,u 2,u 3) = (3,2,0,1) ∧
    Same (shortBag 3) 3 s u ∧ ¬ Same (shortBag 2) 3 s u ∧
    s 4 = u 4 ∧ ¬ Same (shortBag 3) 4 s u := by
  let v := fun i => if i = 3 then 3 else pattern i
  let s := realize 3 v
  let u := realize 3 (v ∘ exchange 1 2)
  have same : Same (shortBag 3) 3 s u :=
    swap_same _ 3 1 2 ⟨by decide,by change 1 < 3; decide⟩
      ⟨by decide,by change 2 < 3; decide⟩ rfl v
  refine ⟨s,u,rfl,rfl,same,?_,rfl,?_⟩
  · intro eq
    have changeStep := fades.2.1 3 (by decide) s u eq
    exact (show ¬ 2 < 1 by decide) (changeStep.mpr (show 0 < 1 by decide))
  rintro ⟨f,_,front,_⟩
  obtain ⟨k,_,_,note⟩ := front 2 ⟨by decide,by change 2 < 3; decide⟩
  have bound : f 2 < 3 := k.2
  have cases : f 2 = 0 ∨ f 2 = 1 ∨ f 2 = 2 := by omega
  rcases cases with h|h|h <;> rw [h] at note <;>
    exact absurd note (by intro h; cases h)

def gap : Channel Nat := ⟨fun i => i ≠ 1, id⟩

theorem restore :
    ∃ s u : Nat → Nat, s 0 = u 0 ∧ s 2 = u 2 ∧ s 2 < s 1 ∧ u 1 < u 2 ∧
      Same gap 2 s u ∧ s 3 = u 3 ∧ ¬ Same gap 3 s u := by
  let s := fun n : Nat => if n = 1 then 2 else 1
  let u := fun n : Nat => if n = 1 then 0 else 1
  refine ⟨s,u,rfl,rfl,by decide +revert,by decide +revert,?_,rfl,?_⟩
  · refine ⟨id,id,?_,fun i h => ⟨h,rfl⟩⟩
    intro i h
    have ni : i ≠ 1 := h.2
    have small := h.1
    rcases (show i = 0 ∨ i = 2 by omega) with rfl|rfl <;> exact ⟨h,rfl,rfl,rfl⟩
  intro same
  have r : Recovers Nat gap 3 2 := read_phase _ _ _
    ⟨⟨by decide,by change 2 ≠ 1; decide⟩,fun _ _ eq => eq⟩
  exact (show 2 ≠ 0 by decide) (r s u same)

/-- Advance every old occurrence by one unit of age without adding any
new tone. The report is indexed by its original occurrences. -/
def after (c : Channel A) : Channel A :=
  ⟨fun i => c.keeps (i+1),fun i => c.mark (i+1)⟩

def intoSilence (P : Type) (c : Channel A) :=
  ∀ (t : Nat) (s u : Nat → P), Same c t s u → Same (after c) t s u

theorem hush (lo hi : P) (ne : lo ≠ hi) (c : Channel A) :
    intoSilence P c ↔ updates P c := by
  constructor
  · intro pause t s u same fresh
    obtain ⟨f,g,front,back⟩ := pause t s u same
    refine ⟨lift f,lift g,?_,?_⟩
    · rintro (_|i) h
      · exact ⟨h,rfl,rfl,fresh.symm⟩
      obtain ⟨k,r,m,p⟩ := front i ⟨Nat.le_of_succ_le_succ h.1,h.2⟩
      exact ⟨⟨Nat.succ_le_succ k.1,k.2⟩,congrArg Nat.succ r,m,p⟩
    rintro (_|i) h
    · exact ⟨h,rfl⟩
    obtain ⟨k,r⟩ := back i ⟨Nat.le_of_succ_le_succ h.1,h.2⟩
    exact ⟨⟨Nat.succ_le_succ k.1,k.2⟩,congrArg Nat.succ r⟩
  intro step
  have ok := (criterion lo hi ne c).mp step
  rintro t s u ⟨f,g,front,back⟩
  refine ⟨f,g,?_,?_⟩
  · intro i h
    have ai := ok.1 i h.2
    obtain ⟨k,r,m,p⟩ := front i ⟨h.1,ai⟩
    obtain ⟨keep,eq⟩ := ok.2 _ _ ai k.2 m.symm h.2
    exact ⟨⟨k.1,keep⟩,r,eq.symm,p⟩
  intro i h
  have ai := ok.1 i h.2
  obtain ⟨k,r⟩ := back i ⟨h.1,ai⟩
  have m := (front _ k).2.2.1
  rw [r] at m
  exact ⟨⟨k.1,(ok.2 _ _ ai k.2 m h.2).1⟩,r⟩

theorem quiet_field (lo hi : P) (ne : lo ≠ hi) (c : Channel A)
    (k : Nat) (ends : window c (k+1)) :
    intoSilence P c ↔ Resolves P c k := by
  rw [hush lo hi ne,finite_field lo hi ne c k ends]

end Boundary

/-!
## Related arguments

How much of the succession heard in recollection can be transferred from the order of the
present act to the order it represents?
-/

namespace Exchange
open Reconstruction

variable {A P : Type}
abbrev Clock := Nat → Nat
def Valid (k t : Nat) (q : Clock) :=
  q 0 = 0 ∧ (∀ j, j ≤ k → q j ≤ t) ∧ (∀ i j, i ≤ j → j ≤ k → q i ≤ q j)
def replay (k t : Nat) (q : Clock) (s : Nat → P) :=
  realize k (fun j => s (t - q j))
def agrees (c : Channel A) (k t : Nat) (q r : Clock) (s u : Nat → P) :=
  Same c k (replay k t q s) (replay k t r u)
def hit (c : Channel A) (k : Nat) (q : Clock) (i : Nat) :=
  ∃ j, live c k j ∧ q j = i
def clear (c : Channel A) (k : Nat) := ∀ j, live c k j → exposed c k j
def reads (P : Type) (c : Channel A) (k t : Nat) (q : Clock) (i : Nat) :=
  ∀ s u : Nat → P, agrees c k t q q s u → s (t-i) = u (t-i)

theorem clock_agreement (k t j : Nat) (q : Clock) (v : Valid k t q)
    (age : j ≤ k) (s : Nat → P) :
    retained (replay k t q s) k j = retained s t (q j) := by
  rw [replay,realized _ _ _ age,span_agreement _ _ _ (v.2.1 _ age)]
  rfl

theorem align (c : Channel A) (k t i : Nat) (q r : Clock)
    (s u : Nat → P) (same : agrees c k t q r s u)
    (atAge : ∃ j, exposed c k j ∧ q j = i ∧ r j = i) :
    s (t-i) = u (t-i) := by
  obtain ⟨j,e,h,g⟩ := atAge
  have b := read_phase c k j e _ _ same
  unfold replay realize at b
  simp only [show k - (k-j) = j by have := e.1.1; omega,h,g] at b
  exact b

theorem common (c : Channel A) (k t : Nat) (q r : Clock) (s u : Nat → P)
    (same : ∀ j, live c k j → s (t-q j) = u (t-r j)) :
    agrees c k t q r s u := by
  refine ⟨id,id,?_,fun _ h => ⟨h,rfl⟩⟩
  intro j h
  refine ⟨h,rfl,rfl,?_⟩
  change retained (replay k t r u) k j = retained (replay k t q s) k j
  rw [replay,replay,realized _ _ _ h.1,realized _ _ _ h.1]
  exact (same j h).symm

theorem missing (c : Channel A) (k t : Nat) (q : Clock) (v : Valid k t q)
    (i : Nat) (age : i ≤ t) (absent : ¬ hit c k q i) (lo hi : P) :
    agrees c k t q q (fun _ => lo) (fun n => if n = t-i then hi else lo) := by
  apply common
  intro j h
  have a := v.2.1 j h.1
  have b : q j ≠ i := fun e => absent ⟨j,h,e⟩
  exact (ite_eq_right (show t - q j ≠ t - i by omega)).symm

theorem recover (lo hi : P) (ne : lo ≠ hi) (c : Channel A) (k t : Nat)
    (q : Clock) (v : Valid k t q) (i : Nat) (age : i ≤ t) (sep : clear c k) :
    reads P c k t q i ↔ hit c k q i := by
  constructor
  · intro read
    apply Classical.byContradiction
    intro no
    have h := read _ _ (missing c k t q v i age no lo hi)
    exact ne (h.trans (ite_eq_left rfl))
  · rintro ⟨j,h,e⟩ s u a
    exact align _ _ _ _ _ _ _ _ a ⟨j,sep j h,e,e⟩

theorem transfer (lo hi : P) (ne : lo ≠ hi) (c : Channel A) (k t : Nat)
    (q : Clock) (v : Valid k t q) (full : Resolves P c k) :
    (∀ i, i ≤ t → reads P c k t q i) ↔ (∀ i, i ≤ t → hit c k q i) := by
  have clean : clear c k :=
    fun j h => (recovery_iff lo hi ne c k j h.1).mp (full j h.1)
  exact ⟨fun h i a => (recover lo hi ne c k t q v i a clean).mp (h i a),
    fun h i a => (recover lo hi ne c k t q v i a clean).mpr (h i a)⟩

def Rise (c : Channel A) (k t : Nat) (q r : Clock) :=
  ∀ s u : Nat → Nat, agrees c k t q r s u → (s (t-1) < s t ↔ u (t-1) < u t)

theorem direction (c : Channel A) (k t : Nat) (q : Clock) (v : Valid k t q)
    (later : 1 ≤ t) (sep : clear c k) : Rise c k t q q ↔ hit c k q 0 ∧ hit c k q 1 := by
  constructor
  · intro good
    constructor
    · apply Classical.byContradiction
      intro no
      have h := good _ _ (missing c k t q v 0 (by omega) no 0 1)
      simp [show t - 1 ≠ t by omega] at h
    · apply Classical.byContradiction
      intro no
      have h := good _ _ (missing c k t q v 1 later no 1 0)
      simp [show t ≠ t - 1 by omega] at h
  · intro hits s u a
    have eq (i) (age : i ≤ t) (h : hit c k q i) :=
      (recover 0 1 (by decide) c k t q v i age sep).mpr h s u a
    rw [eq 1 later hits.2,show s t = u t from eq 0 (Nat.zero_le t) hits.1]

theorem visible (n k : Nat) : clear (horizon n) k :=
  fun _ h => ⟨h,fun _ _ e => e⟩

theorem rushed : Resolves Nat (horizon 2) 1 ∧
    ¬ Rise (horizon 2) 1 2 (fun j => 2*j) (fun j => 2*j) := by
  have v : Valid 1 2 (fun j => 2*j) := ⟨rfl,by intro j h; dsimp; omega,by intros; dsimp; omega⟩
  refine ⟨(horizon_iff 0 1 (by decide) 1 2).mpr (by decide),?_⟩
  intro good
  obtain ⟨j,_,e⟩ := ((direction _ _ _ _ v (by decide) (visible 2 1)).mp good).2
  dsimp at e
  omega

theorem lingering : ¬ Rise (horizon 2) 4 2 (fun j => j/2) (fun j => j/2) ∧
    Rise (horizon 3) 4 2 (fun j => j/2) (fun j => j/2) ∧
    Rise (horizon 2) 2 2 id id := by
  have v : Valid 4 2 (fun j => j/2) := ⟨rfl,by intro j h; dsimp; omega,by intros; dsimp; omega⟩
  have direct : Valid 2 2 id := ⟨rfl,fun _ h => h,fun _ _ h _ => h⟩
  refine ⟨?_,(direction _ _ _ _ v (by decide) (visible 3 4)).mpr
    ⟨⟨0,⟨by decide,by simp [horizon]⟩,rfl⟩,⟨2,⟨by decide,by simp [horizon]⟩,rfl⟩⟩,
    (direction _ _ _ _ direct (by decide) (visible 2 2)).mpr
    ⟨⟨0,⟨by decide,by simp [horizon]⟩,rfl⟩,⟨1,⟨by decide,by simp [horizon]⟩,rfl⟩⟩⟩
  intro good
  obtain ⟨j,⟨_,small⟩,e⟩ := ((direction _ _ _ _ v (by decide) (visible 2 4)).mp good).2
  change j < 2 at small
  dsimp at e
  omega

def Covers (k t : Nat) (q : Clock) := ∀ i, i ≤ t → ∃ j, j ≤ k ∧ q j = i
def Direct (k t : Nat) (q r : Clock) (s u : Nat → P) :=
  ∀ j, j ≤ k → s (t-q j) = u (t-r j)

theorem ordered (c : Channel A) (k t : Nat) (q r : Clock) (s u : Nat → P)
    (full : Resolves P c k) (same : agrees c k t q r s u) : Direct k t q r s u := by
  intro j e
  have h := full j e _ _ same
  unfold replay realize at h
  rw [show k - (k-j) = j by omega] at h
  exact h

def qA (j : Nat) := if j ≤ 2 then j else j-1
def qB (j : Nat) := j-1
def flatEnd (i : Nat) := min i 2
def riseEnd (i : Nat) := if i = 0 then 0 else if i = 3 then 2 else 1

theorem stretch :
    Valid 4 3 qA ∧ Valid 4 3 qB ∧ Covers 4 3 qA ∧ Covers 4 3 qB ∧
    Resolves Nat (horizon 5) 4 ∧
    agrees (horizon 5) 4 3 qA qB flatEnd riseEnd ∧
    flatEnd 2 = flatEnd 3 ∧ riseEnd 2 < riseEnd 3 ∧
    ¬ Rise (horizon 5) 4 3 qA qB := by
  have same : agrees (horizon 5) 4 3 qA qB flatEnd riseEnd := by
    apply common
    rintro j ⟨e,_⟩
    match j with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _+5 => omega
  have ca : Covers 4 3 qA := by
    intro i a
    by_cases e : i ≤ 2
    · exact ⟨i,by omega,by simp [qA,e]⟩
    · exact ⟨4,by decide,by change 3 = i; omega⟩
  have cb : Covers 4 3 qB := fun i a => ⟨i+1,by omega,rfl⟩
  refine ⟨⟨rfl,?_,?_⟩,⟨rfl,?_,?_⟩,ca,cb,
    (horizon_iff 0 1 (by decide) 4 5).mpr (by decide),same,rfl,by decide,?_⟩
  · intros; unfold qA; split <;> omega
  · intros; unfold qA; split <;> split <;> omega
  · intros; unfold qB; omega
  · intros; unfold qB; omega
  · intro rise
    exact Nat.lt_irrefl 2 ((rise _ _ same).mpr (by decide))

theorem no_jump {k t j : Nat} {q : Clock} (v : Valid k t q) (cov : Covers k t q)
    (e : j + 1 ≤ k) : q j ≤ q (j+1) ∧ q (j+1) ≤ q j + 1 := by
  refine ⟨v.2.2 j _ (by omega) e,?_⟩
  apply Classical.byContradiction
  intro h
  have := v.2.1 _ e
  obtain ⟨n,a,b⟩ := cov (q j+1) (by omega)
  by_cases c : n ≤ j
  · have := v.2.2 _ _ c (by omega)
    omega
  · have := v.2.2 (j+1) n (by omega) a
    omega

def distinct (t : Nat) (s : Nat → P) :=
  ∀ i, i+1 ≤ t → s (t-i) ≠ s (t-(i+1))

theorem changing {k t : Nat} {q r : Clock} {s u : Nat → P}
    (v : Valid k t q) (w : Valid k t r) (cq : Covers k t q) (cr : Covers k t r)
    (d : Direct k t q r s u) (a : distinct t s) (b : distinct t u) :
    ∀ i, i ≤ t → s (t-i) = u (t-i) := by
  have eq : ∀ j, j ≤ k → q j = r j := by
    intro j
    induction j with
    | zero => exact fun _ => v.1.trans w.1.symm
    | succ j ih =>
      intro e
      have qa := no_jump v cq e
      have ra := no_jump w cr e
      have z := ih (by omega)
      have prev := d j (by omega)
      have here := d (j+1) e
      by_cases u1 : q (j+1) = q j
      · by_cases u2 : r (j+1) = r j
        · omega
        · have := w.2.1 _ e
          rw [u1,show r (j+1) = r j + 1 by omega] at here
          exact (b _ (by omega) (prev.symm.trans here)).elim
      · by_cases u2 : r (j+1) = r j
        · have := v.2.1 _ e
          rw [u2,show q (j+1) = q j + 1 by omega] at here
          exact (a (q j) (by omega) (prev.trans here.symm)).elim
        · omega
  intro i a
  obtain ⟨j,e,b⟩ := cq i a
  have h := d j e
  rwa [← eq j e,b] at h

def LastChange (t : Nat) (s : Nat → P) (v : P) :=
  ∃ i, i ≤ t ∧ s (t-i) = v ∧ v ≠ s t ∧ ∀ j, j < i → s (t-j) = s t

theorem earliest {q : Clock} {i k t : Nat} (cov : Covers k t q) (a : i ≤ t) :
    ∃ j, j ≤ k ∧ q j = i ∧ ∀ n, n < j → q n ≠ i := by
  have recu : ∀ j, j ≤ k → q j = i →
      ∃ m, m ≤ k ∧ q m = i ∧ ∀ n, n < m → q n ≠ i := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj e
      by_cases earlier : ∃ n, n < j ∧ q n = i
      · obtain ⟨n,h,p⟩ := earlier
        exact ih n h (by omega) p
      · exact ⟨j,hj,e,fun n h p => earlier ⟨n,h,p⟩⟩
  obtain ⟨j,h,e⟩ := cov _ a
  exact recu j h e

theorem change_map {k t : Nat} {q r : Clock} {s u : Nat → P}
    (a : Valid k t q) (b : Valid k t r) (cq : Covers k t q) (cr : Covers k t r)
    (d : Direct k t q r s u) (x : P) (last : LastChange t s x) : LastChange t u x := by
  obtain ⟨i,h,p,n,c⟩ := last
  obtain ⟨j,e,qj,first⟩ := earliest cq h
  have nowEq := d 0 (Nat.zero_le k)
  rw [a.1,b.1,Nat.sub_zero] at nowEq
  have same := d j e
  rw [qj,p] at same
  refine ⟨r j,b.2.1 _ e,same.symm,fun h => n (h.trans nowEq.symm),?_⟩
  intro y z
  have := b.2.1 j e
  obtain ⟨m,f,rm⟩ := cr y (by omega)
  have mj : m < j := by
    by_cases h : j ≤ m
    · have := b.2.2 _ _ h f
      omega
    · omega
  have := a.2.2 m j (by omega) e
  have := first m mj
  rw [← rm,← d m f,c _ (by omega),nowEq]

theorem last_change {k t : Nat} {q r : Clock} {s u : Nat → P}
    (a : Valid k t q) (b : Valid k t r) (cq : Covers k t q) (cr : Covers k t r)
    (d : Direct k t q r s u) (x : P) : LastChange t s x ↔ LastChange t u x :=
  ⟨change_map a b cq cr d x,change_map b a cr cq (fun _ h => (d _ h).symm) x⟩

-- A third sequence is the earlier experience. Compare this to what is recalled.
def hearing (i : Nat) := if i = 3 then 3 else pattern i
def remembered := realize 3 hearing
def different := realize 3 (hearing ∘ exchange 1 2)

theorem inversion : Resolves Nat (horizon 4) 3 ∧
    agrees (horizon 4) 3 3 id id remembered remembered ∧
    (∀ i, i ≤ 3 → different i = remembered (exchange 1 2 i)) ∧
    Same pastPresent 3 remembered different ∧
    remembered 0 = different 0 ∧ remembered 3 = different 3 ∧
    remembered 3 < remembered 2 ∧ different 2 < different 3 ∧
    ¬ Same (horizon 2) 3 remembered different := by
  refine ⟨(horizon_iff 0 1 (by decide) 3 4).mpr (by decide),
    common _ _ _ _ _ _ _ (fun _ _ => rfl),?_,
    swap_same pastPresent 3 1 2 ⟨by decide,trivial⟩ ⟨by decide,trivial⟩ rfl hearing,
    rfl,rfl,by decide,by decide,?_⟩
  · intro i h
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _+4 => omega
  · intro same
    have e := last_pair _ _ _ (by decide) same
    exact (show (2 : Nat) ≠ 0 by decide) (congrArg Prod.fst e)

theorem check_pair {t : Nat} {s u : Nat → Nat} (later : 1 ≤ t)
    (matchFresh : Same (horizon 2) t s u) :
    (s (t-1) < s t ↔ u (t-1) < u t) := by
  obtain ⟨a,b⟩ := Prod.mk.inj (last_pair _ _ _ later matchFresh)
  rw [a,b]

theorem corroborate {c : Channel A} {k t : Nat} {q r : Clock}
    {s u original another : Nat → Nat}
    (later : 1 ≤ t) (g : Rise c k t q r) (same : agrees c k t q r s u)
    (first : Same (horizon 2) t original s)
    (second : Same (horizon 2) t another u) :
    (original (t-1) < original t ↔ another (t-1) < another t) :=
  (check_pair later first).trans ((g _ _ same).trans (check_pair later second).symm)

theorem partial_check : (∀ s u : Nat → Nat, Same (horizon 2) 3 s u →
    (s 2 < s 3 ↔ u 2 < u 3)) ∧
    (∃ s u : Nat → Nat, Same (horizon 2) 3 s u ∧ s 0 ≠ u 0) := by
  refine ⟨fun _ _ h => check_pair (by decide) h,?_⟩
  let a := fun _ : Nat => (0 : Nat)
  let b := fun i : Nat => if i = 0 then 1 else 0
  refine ⟨a,b,⟨id,id,?_,fun _ h => ⟨h,rfl⟩⟩,by decide +revert⟩
  rintro j ⟨h,p⟩
  refine ⟨⟨h,p⟩,rfl,rfl,?_⟩
  change j < 2 at p
  match j with
  | 0 | 1 => rfl
  | _+2 => omega

theorem one_sided : Rise (horizon 4) 3 3 id id ∧
    agrees (horizon 4) 3 3 id id remembered remembered ∧
    Same (horizon 2) 3 remembered remembered ∧
    Same pastPresent 3 different remembered ∧
    ¬ (remembered 2 < remembered 3 ↔ different 2 < different 3) := by
  have v : Valid 3 3 id := ⟨rfl,fun _ h => h,fun _ _ h _ => h⟩
  have e := inversion.2.2.2.1
  obtain ⟨f,g,h,i⟩ := e
  refine ⟨(direction _ _ _ _ v (by decide) (visible 4 3)).mpr
    ⟨⟨0,⟨by decide,by simp [horizon]⟩,rfl⟩,⟨1,⟨by decide,by simp [horizon]⟩,rfl⟩⟩,
    inversion.2.1,⟨id,id,fun _ a => ⟨a,rfl,rfl,rfl⟩,fun _ a => ⟨a,rfl⟩⟩,
    ⟨g,f,?_,fun j a => ⟨(h j a).1,(h j a).2.1⟩⟩,by decide⟩
  intro j a
  obtain ⟨b,d⟩ := i j a
  obtain ⟨_,_,m,p⟩ := h _ b
  rw [d] at m p
  exact ⟨b,d,m.symm,p.symm⟩

end Exchange

end Philosophy.Arguments.Retention
end
