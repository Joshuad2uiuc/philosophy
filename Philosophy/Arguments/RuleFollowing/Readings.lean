module

public import Philosophy.Arguments.RuleFollowing.Reconstruction

/-!
# Kripke on Wittgenstein — Rule-following

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.RuleFollowing

/-!
## Alternative premises

How much of ordinary counting forces 68 plus 57 to equal 125?
-/

namespace Alternatives
open Reconstruction
def fixed (a : Arithmetic) (n : Nat) := ∀ i, i < n → a.step i = i+1
variable {a : Arithmetic}

theorem local_sum (r : recursion a.step a.add) {n : Nat} (h : fixed a n)
    (x y : Nat) (small : x+y ≤ n) : a.add x y = x+y := by
  induction y with
  | zero => exact r.1 x
  | succ y ih =>
    have g := r.2 x y
    rw [h y (by omega),ih (by omega), h (x+y) (by omega)] at g
    exact g

theorem moved (k : Nat) (b : 1 < k) : fixed (reinterpret (swap k b)) (k-1) :=
  fun i h => short_reply b (.successor i) (show i+1 < k by omega)

theorem threshold (n : Nat) :
    (∀ a, laws a → fixed a n → a.add 68 57 = 125) ↔ 125 ≤ n := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro low
    have force := all _ (laws_preserved (swap 125 (by decide)))
      (fun i h => moved 125 (by decide) i (by omega))
    exact absurd (force.symm.trans third_answer) (by decide)
  · intro enough _ law h
    exact local_sum law.1 h 68 57 enough

theorem later : ∃ a, laws a ∧ fixed a 125 ∧ a.add 68 57 = 125 ∧ a.add 125 1 = 127 :=
  ⟨_,laws_preserved (swap 126 (by decide)),moved 126 (by decide),
    (threshold 125).mpr (by decide) _ (laws_preserved _) (moved 126 (by decide)),
    changed (k:=126) (by decide)⟩

theorem inject (l : laws a) (x y : Nat)
    (h : generate a.step x = generate a.step y) : x = y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ y => exact False.elim (l.2.2.2.1 _ h.symm)
  | succ x ih =>
    cases y with
    | zero => exact False.elim (l.2.2.2.1 _ h)
    | succ y => exact congrArg Nat.succ (ih y (l.2.2.1 _ _ h))

theorem position (l : laws a) (x y : Nat) :
    a.add (generate a.step x) (generate a.step y) = generate a.step (x+y) := by
  induction y with
  | zero => exact l.1.1 _
  | succ y ih => rw [generate, l.1.2, ih]; rfl

theorem no_five (l : laws a) (p : generate a.step 5 = 5)
    (q : generate a.step 68 = 68) (r : generate a.step 57 = 57) : a.add 68 57 ≠ 5 := by
  intro h
  have e := position l 68 57
  rw [q,r,h] at e
  exact absurd (inject l 5 (68+57) (p.trans e)) (by decide)
end Alternatives

/-!
## Boundary case

Does a correction to 125 tell us which operation a speaker meant in the past?
-/

namespace Boundary
open Reconstruction

def target := Query.sum 68 57
structure Session where
  first : Nat
  again : Query
  last : Nat

def right (s : Session) := s.first = reply standard target
def strict (s : Session) := right s ∧ s.last = reply standard s.again
def corrected (s : Session) := s.again = target ∧ s.last = reply standard target
def keep (s : Session) := strict s ∨ corrected s

def revises : Session := ⟨5,target,125⟩
def insists : Session := ⟨5,target,5⟩
def other : Session := ⟨5,.sum 67 58,125⟩

theorem contrast :
    revises.first = insists.first ∧ ¬ right revises ∧
    ¬ strict revises ∧ keep revises ∧ ¬ keep insists := by
  have n : ¬ right revises := by change 5 ≠ 125; decide
  have k : ¬ right insists := n
  exact ⟨rfl,n,fun h => n h.1,Or.inr ⟨rfl,rfl⟩,
    fun h => h.elim (fun u => k u.1) (fun u => (by decide : 5 ≠ 125) u.2)⟩

theorem adjacent :
    other.last = revises.last ∧ other.last = reply standard other.again ∧
    ¬ keep other := by
  have n : ¬ right other := contrast.2.1
  refine ⟨rfl,rfl,?_⟩
  rintro (h|h)
  · exact n h.1
  · cases h.1

theorem lapse (s : Session) (error : ¬ right s) :
    keep s ↔ s.again = target ∧ s.last = 125 :=
  ⟨fun h => h.elim (fun u => False.elim (error u.1)) id,Or.inr⟩

def literal (f : Op) (s : Session) := f 68 57 = s.first ∧ f 68 57 = s.last

theorem no_transcript :
    literal quus insists ∧ ¬ ∃ f, literal f revises := by
  refine ⟨⟨kripke.2.1,kripke.2.1⟩,?_⟩
  rintro ⟨_,a,b⟩
  exact (by decide : 5 ≠ 125) (a.symm.trans b)

def recheck (more : Nat → Test) := Test.ask target more
def repaired (a : Arithmetic) : Session := ⟨5,target,reply a target⟩

theorem rival (more : Nat → Test) (limit : Nat) :
    ∃ a, laws a ∧ repaired a = revises ∧ keep (repaired a) ∧
      run a (recheck more) = run standard (recheck more) ∧
      (∃ x, limit < x ∧ a.add x 1 ≠ plus x 1) ∧ a.step ≠ Nat.succ := by
  obtain ⟨a,lawsA,same,x,big,diff⟩ := indistinguishable (recheck more) limit
  have h : reply a target = 125 := by
    have e := congrArg Prod.fst same
    exact (Prod.mk.inj (List.cons.inj e).1).2
  have back : repaired a = revises := by unfold repaired; rw [h]; rfl
  refine ⟨a,lawsA,back,back.symm ▸ contrast.2.2.2.1,same,⟨x,big,diff⟩,?_⟩
  intro eq
  have recu := lawsA.1
  rw [eq] at recu
  exact diff (congrFun (congrFun ((fixed_successor _).mp recu) x) 1)

def oneFaithful (f : Op) :=
  f 68 57 = revises.first ∨ f 68 57 = revises.last

theorem reversal (past : List (Nat × Nat))
    (small : ∀ p ∈ past, p.1 < 57 ∧ p.2 < 57) :
    agrees plus plus past ∧ agrees plus quus past ∧
    oneFaithful plus ∧ oneFaithful quus ∧
    plus 68 57 ≠ revises.first ∧ plus 68 57 = revises.last ∧
    quus 68 57 = revises.first ∧ quus 68 57 ≠ revises.last ∧
    keep revises :=
  ⟨fun _ _ => rfl,(quus_iff past).mpr small,Or.inr rfl,Or.inl kripke.2.1,
    by decide,rfl,kripke.2.1,by decide,contrast.2.2.2.1⟩

theorem selection (f : Op) (menu : f = plus ∨ f = quus) :
    (f 68 57 = revises.last ↔ f = plus) ∧
    (f 68 57 = revises.first ↔ f = quus) := by
  have n : plus ≠ quus := fun h =>
    (by decide : plus 68 57 ≠ quus 68 57) (congrFun (congrFun h _) _)
  rcases menu with e|e
  · subst f
    exact ⟨iff_of_true rfl rfl, iff_of_false (by decide) n⟩
  · subst f
    exact ⟨iff_of_false (by decide) (Ne.symm n),iff_of_true kripke.2.1 rfl⟩

def prepend : List (Nat × Nat) → Test → Test
  | [], t => t
  | p::ps, t => .ask (.sum p.1 p.2) (fun _ => prepend ps t)

theorem extract (past : List (Nat × Nat)) (a : Arithmetic) (t : Test)
    (eq : run a (prepend past t) = run standard (prepend past t)) :
    agrees plus a.add past ∧ run a t = run standard t := by
  induction past with
  | nil => exact ⟨fun _ h => False.elim (by cases h),eq⟩
  | cons p ps ih =>
    have matching := List.cons.inj (congrArg Prod.fst eq)
    have verdict := congrArg Prod.snd eq
    have tail := ih (Prod.ext matching.2 verdict)
    refine ⟨?_,tail.2⟩
    intro q h
    rcases List.mem_cons.mp h with e|mem
    · subst q
      exact (Prod.mk.inj matching.1).2.symm
    · exact tail.1 _ mem

theorem enlarged (past : List (Nat × Nat)) (more : Nat → Test) (limit : Nat) :
    ∃ a, laws a ∧ agrees plus a.add past ∧ a.add 68 57 = revises.last ∧
      run a (recheck more) = run standard (recheck more) ∧
      (∃ x, limit < x ∧ a.add x 1 ≠ plus x 1) ∧
      a.add ≠ plus ∧ a.add ≠ quus := by
  obtain ⟨a,ok,eq,x,h,n⟩ := indistinguishable (prepend past (recheck more)) limit
  obtain ⟨old,new⟩ := extract past a _ eq
  have same : a.add 68 57 = revises.last :=
    (Prod.mk.inj (List.cons.inj (congrArg Prod.fst new)).1).2
  refine ⟨a,ok,old,same,new,⟨x,h,n⟩,fun e => n (congrFun (congrFun e _) _),?_⟩
  intro e
  rw [e] at same
  exact (by decide : quus 68 57 ≠ revises.last) same

theorem zero (a : Arithmetic) (h : laws a) : a.add ≠ quus := by
  intro eq
  have z := h.1.1 57
  rw [eq] at z
  exact kripke.2.2 z
end Boundary

/-!
## Related arguments

Which patterns of hypothetical errors leave a unique addition operation compatible with a
speaker’s responses?
-/

namespace Exchange
open Reconstruction

def near (a b : Op) (x : Nat) := ∃ n, ∀ z, n ≤ z → a x z = b x z
theorem through (a b c : Op) (x : Nat) (e : near a c x) (f : near b c x) : near a b x := by
  obtain ⟨m,h⟩ := e
  obtain ⟨n,k⟩ := f
  exact ⟨m+n,fun z l => (h z (by omega)).trans (k z (by omega)).symm⟩

theorem cancel (a : Arithmetic) (lawsA : laws a) (z x y : Nat)
    (h : a.add x z = a.add y z) : x = y := by
  obtain ⟨k,rfl⟩ := lawsA.2.1 z
  induction k with
  | zero => simpa [generate,lawsA.1.1] using h
  | succ k ih =>
    rw [generate,lawsA.1.2,lawsA.1.2] at h
    exact ih (lawsA.2.2.1 _ _ h)

theorem large (f : Nat → Nat) (inj : ∀ x y, f x = f y → x = y) (m n : Nat) :
    ∃ z, m ≤ z ∧ n ≤ f z := by
  induction n generalizing m with
  | zero => exact ⟨m, Nat.le_refl _, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨x,h,u⟩ := ih m
    obtain ⟨y,k,v⟩ := ih (x+1)
    have d : f x ≠ f y := fun e => by have := inj _ _ e; omega
    by_cases p : n+1 ≤ f x
    · exact ⟨x,h,p⟩
    exact ⟨y,by omega,by omega⟩

theorem transfer (a b : Arithmetic) (la : laws a) (lb : laws b) (x y t : Nat)
    (rx : near a.add b.add x) (ry : near a.add b.add y)
    (rt : near a.add b.add t) (hit : a.add x y = t) : b.add x y = t := by
  obtain ⟨m,u⟩ := rx
  obtain ⟨n,v⟩ := ry
  obtain ⟨k,r⟩ := rt
  have inj : ∀ i j, a.add y i = a.add y j → i = j := by
    intro i j h
    rw [la.2.2.2.2.1 y i,la.2.2.2.2.1 y j] at h
    exact cancel a la y i j h
  obtain ⟨z,h,p⟩ := large (a.add y) inj (n+k) m
  apply cancel b lb z
  rw [←lb.2.2.2.2.2,←v z (by omega),←u _ p,la.2.2.2.2.2,hit,r z (by omega)]

theorem unique (a b : Arithmetic) (la : laws a) (lb : laws b) (record : Op)
    (h : ∀ i, near a.add record i) (e : ∀ i, near b.add record i) : a.add = b.add := by
  have d := fun i => through _ _ _ i (h i) (e i)
  funext x y
  exact (transfer a b la lb x y _ (d x) (d y) (d _) rfl).symm

theorem ordinary : laws standard := by
  exact laws_preserved ⟨id,fun _ => rfl,rfl⟩

theorem single_bad (a : Arithmetic) (la : laws a) (k : Nat)
    (h : ∀ i, i ≠ k → near a.add plus i) : a.add = plus := by
  have all : ∀ i j, i ≠ k → j ≠ k → a.add i j = i + j := by
    intro i j di dj
    have rev : ∀ n, n ≠ k → near plus a.add n := by
      intro n hn
      obtain ⟨m,u⟩ := h n hn
      exact ⟨m,fun z l => (u z l).symm⟩
    by_cases e : a.add i j = k
    · by_cases d : i+j = k
      · exact e.trans d.symm
      exact transfer standard a ordinary la i j _ (rev _ di) (rev _ dj) (rev _ d) rfl
    exact (transfer a standard la ordinary i j _ (h _ di) (h _ dj) (h _ e) rfl).symm
  have zero : ∀ j, a.add 0 j = j := fun j => (la.2.2.2.2.1 _ _).trans (la.1.1 _)
  by_cases kz : k = 0
  · subst k
    funext x y
    by_cases xx : x = 0
    · subst x; simp [zero,plus]
    by_cases yy : y = 0
    · subst y; exact la.1.1 x
    exact all _ _ xx yy
  have positive : ∀ z, a.add k z ≠ 0 := by
    intro z
    obtain ⟨n,rfl⟩ := la.2.1 z
    cases n with
    | zero => simpa [generate,la.1.1] using kz
    | succ n => rw [generate,la.1.2]; exact la.2.2.2.1 _
  let t := if k = 1 then 2 else 1
  have tk : t ≠ k := by unfold t; split <;> omega
  have tz : t ≠ 0 := by unfold t; split <;> omega
  have neq : a.add k t ≠ k := by
    intro eq
    exact tz (cancel _ la k t 0 ((la.2.2.2.2.1 _ _).trans (eq.trans (zero _).symm)))
  have grow : t ≤ a.add k t := by
    have := positive t
    by_cases e : k = 1
    · have u : t = 2 := by simp [t,e]
      omega
    have u : t = 1 := by simp [t,e]
    omega
  have inc : a.add k t = k+t := by
    by_cases bad : a.add k t - t = k
    · omega
    have e := all _ _ bad tk
    rw [Nat.sub_add_cancel grow] at e
    exact False.elim (bad (cancel _ la t _ _ e))
  have repaired : near a.add plus k := by
    obtain ⟨n,u⟩ := h _ neq
    refine ⟨n+t+k+1,?_⟩
    intro z le
    have eq := u (z-t) (by omega)
    rw [←la.2.2.2.2.2, all t _ tk (by omega),inc] at eq
    rw [show t + (z-t) = z by omega] at eq
    unfold plus at *
    omega
  exact unique _ standard la ordinary plus
    (fun i => if d : i = k then d.symm ▸ repaired else h _ d)
    (fun _ => ⟨0,fun _ _ => rfl⟩)

def faulty (x y : Nat) := if y = 57 then 5 else x+y
theorem wrong_target :
    faulty 68 57 = 5 ∧ (∀ x, near plus faulty x) ∧
    ∀ a : Arithmetic, laws a → near a.add faulty 68 → near a.add faulty 57 →
      near a.add faulty 125 → a.add 68 57 = 125 := by
  have good : ∀ x, near plus faulty x :=
    fun _ => ⟨58,fun z h => by simp [faulty,plus,show z ≠ 57 by omega]⟩
  exact ⟨rfl,good,fun a la x y t => transfer standard a ordinary la _ _ _
    (through _ _ _ _ (good _) x) (through _ _ _ _ (good _) y)
    (through _ _ _ _ (good _) t) rfl⟩

def rival := reinterpret (swap 125 (by decide))
theorem two_bad :
    laws rival ∧ (∀ x y, x < 57 → y < 57 → rival.add x y = plus x y) ∧
    (∀ i, near rival.add plus i ↔ i ≠ 125 ∧ i ≠ 126) ∧ rival.add 68 57 = 126 := by
  refine ⟨laws_preserved _,fun x y dx dy =>
    short_reply (k:=125) (by decide) (.sum x y) (show x+y < 125 by omega),
    ?_,third_answer⟩
  intro i
  have eq : ∀ z, 126 < z → rival.add i z = exchange 125 i + z := by
    intro z h
    change exchange 125 (exchange 125 i + exchange 125 z) = _
    rw [show exchange 125 z = z by unfold exchange; split <;> first | omega | split <;> omega]
    generalize exchange 125 i = q
    unfold exchange
    split <;> first | omega | split <;> omega
  constructor
  · rintro ⟨n,u⟩
    have h := u (n+127) (by omega)
    rw [eq _ (by omega)] at h
    unfold exchange plus at h
    split at h <;> first | omega | split at h <;> omega
  · rintro ⟨a,b⟩
    exact ⟨127,fun z p => by rw [eq _ (by omega)]; simp [exchange,a,b,plus]⟩

def finite (n : Nat) (a : Arithmetic) (x y : Nat) :=
  if x ≤ n ∧ y ≤ n then some (a.add x y) else none
theorem ceiling_fails (n : Nat) (t : Test) :
    ∃ a : Arithmetic, laws a ∧ finite n a = finite n standard ∧
      run a t = run standard t ∧ ∃ i, n < i ∧ a.add i 1 ≠ plus i 1 := by
  let k := ceiling t + n + n + 3
  have d : 1 < k := by unfold k; omega
  refine ⟨reinterpret (swap k d),laws_preserved _,?_,same_run d t (by unfold k; omega),
    k-1,by unfold k; omega,?_⟩
  · funext x y
    unfold finite
    split
    · exact congrArg some (show (reinterpret (swap k d)).add x y = standard.add x y from
        short_reply d (.sum x y) (show x+y < k by unfold k; omega))
    rfl
  rw [changed]
  unfold plus
  omega
end Exchange

end Philosophy.Arguments.RuleFollowing
end
