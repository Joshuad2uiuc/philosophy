module

public import Philosophy.Arguments.Luminosity.Reconstruction

/-!
# Williamson — The argument against luminosity

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Luminosity

/-!
## Alternative premises

How much mismatch can the two belief and feeling cutoffs tolerate?
-/

namespace Alternatives
open Reconstruction
variable {n k j : Nat}

def constraints (n k j : Nat) (P K : Profile) :=
  attends n P K ∧ factive n (cold k) P ∧ factive n (cold k) K ∧
    (∀ i, i ≤ n → K i → believes n j i) ∧ coarse n (cold k) (believes n j) K

theorem early (hot : k < n) (low : j < k) {P K : Profile}
    (h : constraints n k j P K) : ¬ P k := by
  intro pos
  have b := h.2.2.2.1 k (by omega) (h.1 k hot pos)
  unfold believes degree at b
  omega

theorem late (hot : k < n) (high : k < j) {P K : Profile}
    (h : constraints n k j P K) : ¬ P k := by
  intro pos
  have b : believes n j (k+1) := by unfold believes degree; omega
  have c := h.2.2.2.2 k (k+1) (by unfold near; omega) (h.1 k hot pos) b
  unfold cold at c
  omega

theorem alignment (hot : k < n) :
    (∃ P K, constraints n k j P K ∧ luminous n (cold k) P) ↔ j = k := by
  constructor
  · rintro ⟨P,K,h,l⟩
    have pos := l k (by omega) (Nat.le_refl _)
    have a : ¬ j < k := fun low => early hot low h pos
    have b : ¬ k < j := fun high => late hot high h pos
    omega
  · intro e
    subst j
    obtain ⟨_,_,f,a,l,c,_,_⟩ := berker_model hot
    exact ⟨_,_,⟨a,f,f,fun _ _ x => x.1,c⟩,l⟩

theorem insufficient (hot : k < n) (start : 0 < k) :
    ∃ P K, constraints n k k P K ∧ K 0 ∧ ¬ luminous n (cold k) P := by
  let K := fun i : Nat => i < k
  have f : factive n (cold k) K := fun _ _ h => Nat.le_of_lt h
  refine ⟨K,K,⟨fun _ _ => id,f,f,?_,?_⟩,start,?_⟩
  · exact fun i hi h => (accurate hot i).mpr (f i hi h)
  · exact fun _ i _ _ => (accurate hot i).mp
  · exact fun l => Nat.lt_irrefl k (l k (by omega) (Nat.le_refl _))
end Alternatives

/-!
## Boundary case

When can nearby mistakes defeat luminosity despite perfect alignment on the actual morning?
-/

namespace Boundary
open Reconstruction
-- At each actual observation i, which alternative pairs of cutoffs
-- (last cold, last confident enough for belief) belong to the same basis?
abbrev Family := Nat → Nat → Prop
def cross (n : Nat) (a : Family) (K : Profile) :=
  ∀ i, i ≤ n → K i → ∀ c b, a c b → cold b i → cold c i
def permitted (k : Nat) (a : Family) (i : Nat) :=
  cold k i ∧ ∀ c b, a c b → cold b i → cold c i
def viable (n k : Nat) (a : Family) :=
  ∃ P K, attends n P K ∧ factive n (cold k) P ∧ factive n P K ∧
    coarse n (cold k) (believes n k) K ∧ cross n a K ∧ luminous n (cold k) P

theorem compatibility {n k : Nat} (hot : k < n) (a : Family) :
    viable n k a ↔ ∀ c b, a c b → min k b ≤ c := by
  constructor
  · rintro ⟨P,K,att,_,_,_,safe,lit⟩ c b h
    have le : min k b ≤ k := Nat.min_le_left _ _
    have lt := Nat.lt_of_le_of_lt le hot
    have kn := att _ lt (lit _ (Nat.le_of_lt lt) le)
    exact safe _ (Nat.le_of_lt lt) kn c b h (Nat.min_le_right _ _)
  · intro order
    refine ⟨cold k,cold k,fun _ _ => id,fun _ _ => id,fun _ _ => id,
      fun _ j _ _ => (accurate hot j).mp,?_,fun _ _ => id⟩
    intro i _ hi c b hab hb
    exact Nat.le_trans (by unfold cold at hi hb; omega : i ≤ min k b) (order _ _ hab)

theorem licenses_margin {n k : Nat} (hot : k < n) (a : Family) :
    (∀ K, factive n (cold k) K → cross n a K → margin n (cold k) K) ↔
    ∃ c b, a c b ∧ c < k ∧ k ≤ b := by
  constructor
  · intro force
    apply Classical.byContradiction
    intro no
    have allowed : permitted k a k := by
      refine ⟨Nat.le_refl _,?_⟩
      intro c b h hb
      exact Nat.le_of_not_gt (fun less => no ⟨c,b,h,less,hb⟩)
    have bad := force (permitted k a) (fun _ _ h => h.1)
      (fun _ _ h => h.2) k hot allowed
    exact Nat.not_succ_le_self k bad
  · rintro ⟨c,b,h,lt,le⟩ K fact safe i hi kn
    have ic : i ≤ k := fact i (Nat.le_of_lt hi) kn
    have small : i ≤ c := safe i (Nat.le_of_lt hi) kn c b h (Nat.le_trans ic le)
    exact Nat.lt_of_le_of_lt small lt

theorem return_case {n k : Nat} {P K : Profile} (hot : k < n) (a : Family)
    (att : attends n P K) (fact : factive n (cold k) K) (safe : cross n a K)
    (risk : ∃ c b, a c b ∧ c < k ∧ k ≤ b) :
    ∃ i, i < n ∧ cold k i ∧ ¬cold k (i+1) ∧ ¬K i ∧ ¬P i :=
  countercase ⟨Nat.zero_le _,Nat.not_le_of_gt hot⟩ att
    ((licenses_margin hot a).mpr risk K fact safe)
-- Actual last cold index 2 on 0,...,4. Both ranges contain actuality.
def banded (x : Nat) := 1 ≤ x ∧ x ≤ 3
def lock (c b : Nat) := banded c ∧ c = b
def mix (c b : Nat) := banded c ∧ banded b
def early (c b : Nat) := (c = 2 ∧ b = 2) ∨ (c = 0 ∧ b = 1)

theorem same_ranges :
    (∀ c, (∃ b, lock c b) ↔ ∃ b, mix c b) ∧
    (∀ b, (∃ c, lock c b) ↔ ∃ c, mix c b) := by
  constructor
  · intro c
    constructor
    · rintro ⟨b,h,rfl⟩
      exact ⟨c,h,h⟩
    · rintro ⟨_,h,_⟩
      exact ⟨c,h,rfl⟩
  · intro b
    constructor
    · rintro ⟨c,h,rfl⟩
      exact ⟨c,h,h⟩
    · rintro ⟨_,_,h⟩
      exact ⟨b,h,rfl⟩

theorem joint :
    viable 4 2 lock ∧ ¬ viable 4 2 mix ∧
    (∀ P K, attends 4 P K → cross 4 mix K → ¬ P 2) ∧
    (∀ K, factive 4 (cold 2) K → cross 4 mix K → margin 4 (cold 2) K) := by
  have bad : mix 1 3 := ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩
  refine ⟨(compatibility (by decide) _).mpr ?_, ?_, ?_,
    (licenses_margin (by decide) _).mpr ⟨1,3,bad,by decide,by decide⟩⟩
  · rintro c _ ⟨_,rfl⟩
    exact Nat.min_le_right _ _
  · intro ok
    exact (by decide : ¬ min 2 3 ≤ 1) ((compatibility (by decide) _).mp ok 1 3 bad)
  · intro P K att safe h
    exact (by decide : ¬ 2 ≤ 1)
      (safe 2 (by decide) (att 2 (by decide) h) 1 3 bad (by decide : 2 ≤ 3))

theorem earlier_failure :
    ¬ viable 4 2 early ∧
    ∃ K, factive 4 (cold 2) K ∧ cross 4 early K ∧ attends 4 K K ∧
      coarse 4 (cold 2) (believes 4 2) K ∧ K 2 ∧ ¬ K 1 ∧ ¬ margin 4 (cold 2) K := by
  have error : early 0 1 := Or.inr ⟨rfl,rfl⟩
  have h : permitted 2 early 2 := by
    refine ⟨Nat.le_refl _,?_⟩
    rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) hb
    · exact hb
    · exact False.elim ((by decide : ¬ 2 ≤ 1) hb)
  refine ⟨?_,permitted 2 early,fun _ _ z => z.1,fun _ _ z => z.2,fun _ _ => id,
    fun _ j _ _ => (accurate (by decide) j).mp,h,?_,?_⟩
  · intro ok
    exact (by decide : ¬ min 2 1 ≤ 0) ((compatibility (by decide) _).mp ok _ _ error)
  · intro z
    exact (by decide : ¬ 1 ≤ 0) (z.2 _ _ error (Nat.le_refl _))
  · intro mar
    exact (by decide : ¬ 3 ≤ 2) (mar 2 (by decide) h)
end Boundary

/-!
## Related arguments

If feeling cold and outright belief end together, can the practical use of the remaining
confidence still defeat knowledge?
-/

namespace Exchange

open Reconstruction

abbrev Menu := Nat → Nat → Prop
abbrev Basis := Nat → Nat → Prop
abbrev Score := Nat → Nat

def acts (M : Menu) (s : Score) : Basis := fun i a => M i a ∧ a ≤ s i
def relies (M : Menu) (s : Score) (floor : Nat) : Basis :=
  fun i a => acts M s i a ∧ floor ≤ s i
def joint (R : Basis) (i j : Nat) := ∃ a, R i a ∧ R j a
def safe (n : Nat) (C K : Profile) (R : Basis) :=
  ∀ i j, near n 1 i j → K i → joint R i j → C j

variable {n : Nat} {C P K : Profile} {R : Basis}

theorem permit (ok : safe n C K R)
    (access : ∀ i, i < n → K i → joint R i (i+1)) :
    margin n C K :=
  fun i h k => ok i (i+1) ⟨by omega,by omega,by omega,by omega⟩ k (access i h k)

theorem uniform (n : Nat) (R : Basis) :
    (∀ c k, factive n c k → safe n c k R → margin n c k) ↔
      ∀ i, i < n → joint R i (i+1) := by
  constructor
  · intro all i h
    apply Classical.byContradiction
    intro no
    have ok : safe n (fun j => j ≠ i+1) (fun j => j = i) R := by
      rintro _ _ _ rfl j rfl
      exact no j
    exact all _ _ (by intro j _ eq; omega) ok i h rfl rfl
  · exact fun a _ _ _ h => permit h (fun i t _ => a i t)

theorem challenge (e : ends n C) (a : attends n P K) (ok : safe n C K R)
    (link : ∀ i, i < n → K i → joint R i (i+1)) :
    ∃ i, i < n ∧ C i ∧ ¬C (i+1) ∧ ¬K i ∧ ¬P i :=
  countercase e a (permit ok link)

def always (price : Nat) : Menu := fun _ j => j = price
abbrev level := degree 100
abbrev half := cold 50
abbrev earlier := cold 49

theorem wager (i : Nat) (h : i ≤ 51) :
    acts (always 48) level i 48 ∧ 100 * level i > 100 * 48 := by
  unfold acts always level degree
  exact ⟨⟨rfl,by omega⟩,by omega⟩

theorem threshold (M : Menu) (floor : Nat) :
    safe 100 half half (relies M level floor) ↔
    ¬(floor ≤ 49 ∧ ∃ a, M 50 a ∧ M 51 a ∧ a ≤ 49) := by
  constructor
  · rintro ok ⟨u,a,i,j,v⟩
    have bad := ok 50 51 (by unfold near; omega) (by unfold half cold; omega)
      ⟨a,⟨⟨i,by unfold level degree; omega⟩,by unfold level degree; omega⟩,
        ⟨⟨j,v⟩,u⟩⟩
    unfold half cold at bad
    omega
  · rintro absent i j nearIJ know ⟨a,⟨⟨m,_⟩,_⟩,⟨⟨q,t⟩,b⟩⟩
    unfold half cold at *
    unfold near at nearIJ
    by_cases good : j ≤ 50
    · exact good
    · have e : i = 50 := by omega
      have f : j = 51 := by omega
      subst i j
      exact (absent ⟨b,a,m,q,t⟩).elim

theorem aligned :
    luminous 100 half (safeBelief 100 50) ∧
    coarse 100 half (believes 100 50) (safeBelief 100 50) ∧
    ¬margin 100 half (safeBelief 100 50) ∧
    ¬fine 100 1 half (safeBelief 100 50) level := by
  obtain ⟨_,_,_,_,l,c,m,f⟩ := berker_model (k := 50) (n := 100) (by decide)
  exact ⟨l,c,m,f⟩

theorem distinction :
    joint (acts (always 48) level) 50 51 ∧
    safe 100 half half (relies (always 48) level 50) ∧
    ¬safe 100 half half (relies (always 48) level 49) ∧
    safe 100 half half (relies (always 50) level 49) := by
  refine ⟨⟨48,(wager _ (by decide)).1,(wager _ (by decide)).1⟩,?_,?_,?_⟩
  · exact (threshold _ _).mpr (fun h => by omega)
  · exact fun h => (threshold _ _).mp h ⟨by decide,48,rfl,rfl,by decide⟩
  · apply (threshold _ _).mpr
    rintro ⟨_,a,m,_,v⟩
    unfold always at m
    omega

def anyUse (R : Basis) : Profile := fun i => ∃ a, R i a
def rotate : Menu := fun i a => if i = 50 then a = 48 else a = 47
abbrev rotation := relies rotate level 49

theorem split :
    anyUse rotation 50 ∧ anyUse rotation 51 ∧
    safe 100 half half rotation ∧ ¬coarse 100 half (anyUse rotation) half := by
  have r : anyUse rotation 51 := ⟨47,⟨rfl,by unfold level degree; omega⟩,by decide⟩
  refine ⟨⟨48,⟨rfl,by decide⟩,by decide⟩,r,(threshold _ _).mpr ?_,?_⟩
  · rintro ⟨_,a,h,k,_⟩
    simp [rotate] at h k
    omega
  · intro h
    exact (Nat.not_succ_le_self 50) (h 50 51 (by unfold near; omega) (Nat.le_refl _) r)

def transfer (n : Nat) (C F : Profile) := ∀ i, i < n → F i → C (i+1)
def proxySafety (n : Nat) (F K : Profile) (R : Basis) :=
  ∀ i, i < n → K i → anyUse R i → F i
def close (n : Nat) (s u : Score) := ∀ i, i < n → s i ≤ u i + 1

theorem confidence {F : Profile} {s u : Score}
    (duplicate : transfer n C F) (shift : close n s u)
    (guarded : ∀ i, i < n → K i → s i ≤ u i + 1 → F i) : margin n C K :=
  fun i h k => duplicate i h (guarded i h k (shift i h))

theorem proxy {F : Profile} {s u : Score}
    (duplicate : transfer n C F) (shift : close n s u)
    (link : ∀ i, i < n → K i → s i ≤ u i + 1 → anyUse R i)
    (ok : proxySafety n F K R) : margin n C K :=
  confidence duplicate shift (fun i h k d => ok i h k (link i h k d))

abbrev nextScore : Score := fun i => level (i+1)
abbrev nearTask := relies (always 48) nextScore 49
abbrev strictTask := relies (always 48) nextScore 50
abbrev following : Profile := fun i => half (i+1)

theorem proxy_test :
    close 100 level nextScore ∧ transfer 100 half following ∧
    ¬anyUse (relies (always 48) level 50) 51 ∧
    anyUse nearTask 50 ∧ ¬proxySafety 100 following half nearTask ∧
    proxySafety 100 half half nearTask ∧ ¬transfer 100 half half ∧
    proxySafety 100 following half strictTask := by
  have use : anyUse nearTask 50 := ⟨48,⟨rfl,by decide⟩,by decide⟩
  have fail : ¬following 50 := Nat.not_succ_le_self _
  refine ⟨fun i _ => by unfold nextScore level degree; omega,fun _ _ f => f,
    fun ⟨_,_,h⟩ => (Nat.not_succ_le_self 49) h,use,
    fun t => fail (t 50 (by decide) (Nat.le_refl _) use),
    fun _ _ c _ => c,fun t => fail (t 50 (by decide) (Nat.le_refl _)),?_⟩
  rintro i _ _ ⟨_,_,h⟩
  unfold nextScore level degree at h
  unfold following half cold
  omega

theorem applied :
    proxySafety 100 following earlier nearTask ∧
    (∀ i, earlier i → anyUse nearTask i) ∧
    (∃ i, i < 100 ∧ half i ∧ ¬half (i+1) ∧ ¬earlier i ∧ ¬earlier i) := by
  have ok : proxySafety 100 following earlier nearTask := by
    intro i _ h _
    unfold earlier cold at h
    unfold following half cold
    omega
  have use : ∀ i, earlier i → anyUse nearTask i := by
    intro i h
    unfold earlier cold at h
    refine ⟨48,⟨rfl,?_⟩,?_⟩ <;> unfold nextScore level degree <;> omega
  have m := proxy proxy_test.2.1 proxy_test.1 (fun i _ k _ => use i k) ok
  exact ⟨ok,use,countercase (C := half) (P := earlier)
    ⟨Nat.zero_le _,by unfold half cold; omega⟩ (fun _ _ h => h) m⟩

def abrupt (i : Nat) := if i ≤ 50 then level i else 0

theorem possible_case : ¬gradual 100 1 abrupt ∧ close 100 abrupt nextScore ∧
    fine 100 1 half half abrupt ∧
    (∀ k, proxySafety 100 following k nearTask → ¬k 50) := by
  refine ⟨fun h => ?_,?_,?_,fun _ h k =>
    (Nat.not_succ_le_self 50) (h 50 (by decide) k proxy_test.2.2.2.1)⟩
  · have b := h 50 (by decide)
    simp [abrupt,level,degree] at b
  · intro i _
    unfold abrupt nextScore level degree
    split <;> omega
  · intro i j _ h t
    unfold half cold at *
    unfold abrupt level degree at t
    split at t <;> split at t <;> omega

end Exchange

end Philosophy.Arguments.Luminosity
end
