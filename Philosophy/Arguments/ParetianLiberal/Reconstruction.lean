module

public import Std

/-!
# Sen — The impossibility of a Paretian liberal

Can a rule respect unanimity if two people can each settle a comparison in just one direction?
-/

@[expose] public section
namespace Philosophy.Arguments.ParetianLiberal

namespace Reconstruction

variable {I X : Type}

abbrev Relation (X : Type) := X → X → Prop
abbrev Profile (I X : Type) := I → Relation X
abbrev Rule (I X : Type) := Profile I X → Relation X

def Strict (r : Relation X) : Prop :=
  (∀ x, ¬ r x x) ∧ ∀ x y z, r x y → r y z → r x z

-- Strict parts of individual weak orders, including ties.
def Ordered (p : Profile I X) : Prop :=
  ∀ i, Strict (p i) ∧ ∀ x y z, ¬ p i x y → ¬ p i y z → ¬ p i x z

def Maximal (r : Relation X) (m : List X) (x : X) : Prop :=
  x ∈ m ∧ ∀ y ∈ m, ¬ r y x

def Chooses (r : Relation X) : Prop :=
  ∀ m : List X, m ≠ [] → ∃ x, Maximal r m x

def Social (f : Rule I X) : Prop :=
  ∀ p, Ordered p → Chooses (f p)

def AllPrefer (p : Profile I X) (x y : X) : Prop := ∀ i, p i x y

def Pareto (f : Rule I X) : Prop :=
  ∀ p, Ordered p → ∀ x y, AllPrefer p x y → f p x y

def Power (f : Rule I X) (i : I) (a b : X) : Prop :=
  ∀ p, Ordered p → p i a b → f p a b

def Controls (f : Rule I X) (i : I) (a b : X) : Prop :=
  a ≠ b ∧ Power f i a b ∧ Power f i b a

def Minimal (f : Rule I X) : Prop :=
  ∃ i j a b c d, i ≠ j ∧ Controls f i a b ∧ Controls f j c d

def scored (u : I → X → Nat) : Profile I X :=
  fun i x y => u i y < u i x

theorem admissible (u : I → X → Nat) : Ordered (scored u) := by
  unfold Ordered Strict scored
  intro i
  exact ⟨⟨fun _ => Nat.lt_irrefl _, fun _ _ _ h g => Nat.lt_trans g h⟩,
    fun _ _ _ h g => by omega⟩

-- Each of a,b,c,d loses on the four-entry menu. Repeated entries
-- permit the same construction for 2, 3 and 4 distinct alternatives.
theorem cycle {r : Relation X} {a b c d : X} (ab : r a b) (cd : r c d)
    (bc : b ≠ c → r b c) (da : d ≠ a → r d a) : ¬ Chooses r := by
  intro h
  obtain ⟨x,hx,hmax⟩ := h [a,b,c,d] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · by_cases eq : d = x
    · subst d; exact hmax c (by simp) cd
    exact hmax d (by simp) (da eq)
  · exact hmax a (by simp) ab
  · by_cases eq : b = x
    · subst b; exact hmax a (by simp) ab
    exact hmax b (by simp) (bc eq)
  · exact hmax c (by simp) cd

-- Sen's one-direction strengthening (1970, p. 154 n.3).
theorem rectangle {f : Rule I X} {i j : I} {a b c d : X}
    (ij : i ≠ j) (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (bd : b ≠ d)
    (pa : Pareto f) (one : Power f i a b) (two : Power f j c d) : ¬ Social f := by
  classical
  let u (t : X) : Nat := if t = b then 1 else if t = a then 2 else if t = d then 3 else 0
  let v (t : X) : Nat := if t = d then 1 else if t = c then 2 else if t = b then 3 else 0
  let w (k : I) : X → Nat := if k = j then v else u
  have ok := admissible w
  have h1 := one _ ok (by simp [scored,w,u,ij,ab])
  have h2 := two _ ok (by simp [scored,w,v,cd])
  intro soc
  refine cycle h1 h2 ?_ ?_ (soc _ ok)
  · intro ne
    apply pa _ ok
    intro k
    by_cases kj : k = j
    · simp [scored,w,v,kj,bd,ne,cd]
    · simp [scored,w,u,kj,Ne.symm ne,Ne.symm ac,cd]
  intro ne
  apply pa _ ok
  intro k
  by_cases kj : k = j
  · simp [scored,w,v,kj,Ne.symm ne,ac,ab]
  · simp [scored,w,u,kj,Ne.symm bd,ne,ab]

theorem liberal_paradox (f : Rule I X) (pa : Pareto f) (rights : Minimal f) :
    ¬ Social f := by
  obtain ⟨i,j,a,b,c,d,ij,⟨ab,one,_⟩,cd,two,rev⟩ := rights
  by_cases h : a ≠ c ∧ b ≠ d
  · exact rectangle ij ab cd h.1 h.2 pa one two
  have ad : a ≠ d := by intro eq; subst d; exact h ⟨Ne.symm cd, Ne.symm ab⟩
  have bc : b ≠ c := by intro eq; subst c; exact h ⟨ab,cd⟩
  exact rectangle ij ab (Ne.symm cd) ad bc pa one rev

-- Extend a given member to a maximal one above it, on a finite menu.
theorem climb {r : Relation X} (ord : Strict r) (m : List X) (x : X) :
    ∃ y, (y = x ∨ r y x) ∧ Maximal r (x :: m) y := by
  induction m with
  | nil =>
    refine ⟨x, .inl rfl, by simp, ?_⟩
    simpa using ord.1 x
  | cons z m ih =>
    obtain ⟨y,above,mem,top⟩ := ih
    by_cases zy : r z y
    · refine ⟨z, .inr ?_, by simp, ?_⟩
      · rcases above with rfl | gt
        · exact zy
        exact ord.2 _ _ _ zy gt
      intro w hw wz
      by_cases eq : w = z
      · subst w; exact ord.1 z wz
      exact top w (by simpa [eq] using hw) (ord.2 _ _ _ wz zy)
    · refine ⟨y,above,?_,?_⟩
      · simp at mem ⊢
        exact mem.imp_right Or.inr
      intro w hw wy
      by_cases eq : w = z
      · subst w; exact zy wy
      exact top w (by simpa [eq] using hw) wy

theorem above_max {r : Relation X} (ord : Strict r) {m : List X} {x : X} (xm : x ∈ m) :
    ∃ y, (y = x ∨ r y x) ∧ Maximal r m y := by
  obtain ⟨y,above,mem,top⟩ := climb ord m x
  refine ⟨y,above,?_,fun z zm => top z (List.mem_cons_of_mem _ zm)⟩
  rcases List.mem_cons.mp mem with rfl | h
  · exact xm
  exact h

theorem has_choice {r : Relation X} (ord : Strict r) : Chooses r := by
  intro m ne
  cases m with
  | nil => contradiction
  | cons x t => obtain ⟨y,_,h⟩ := climb ord t x; exact ⟨y,h⟩

theorem strict_pareto (i : I) {p : Profile I X} (ok : Ordered p) :
    Strict (AllPrefer p) :=
  ⟨fun x h => (ok i).1.1 x (h i),
   fun _ _ _ h k j => (ok j).1.2 _ _ _ (h j) (k j)⟩

-- All additional comparisons share their winner (or share their loser).
-- No such edge can reverse an existing unanimous comparison.
theorem common_endpoint {r e : Relation X} (ord : Strict r)
    (compat : ∀ x y, e x y → ¬ r y x ∧ x ≠ y)
    {a : X} (common : (∀ x y, e x y → x = a) ∨ (∀ x y, e x y → y = a)) :
    Chooses (fun x y => r x y ∨ e x y) := by
  intro m ne
  obtain ⟨t,tm,top⟩ := has_choice ord m ne
  rcases common with winner | loser
  · by_cases am : a ∈ m
    · obtain ⟨z,za,zm,maxz⟩ := above_max ord am
      refine ⟨z,zm,?_⟩
      rintro x xm (h | h)
      · exact maxz x xm h
      have eq := winner x z h
      subst x
      exact za.elim (Ne.symm (compat _ _ h).2) (compat _ _ h).1
    refine ⟨t,tm,?_⟩
    rintro x xm (h | h)
    · exact top x xm h
    exact am (winner x t h ▸ xm)
  by_cases extra : ∃ x ∈ m, e x t
  · obtain ⟨x,xm,h⟩ := extra
    obtain ⟨z,zx,zm,maxz⟩ := above_max ord xm
    refine ⟨z,zm,?_⟩
    rintro w wm (g | g)
    · exact maxz w wm g
    have eq : z = t := (loser w z g).trans (loser x t h).symm
    subst z
    exact zx.elim (Ne.symm (compat _ _ h).2) (compat _ _ h).1
  exact ⟨t,tm,fun x xm h => h.elim (top x xm) (fun e => extra ⟨x,xm,e⟩)⟩

theorem one_way_iff {i j : I} {a b c d : X} (ij : i ≠ j) (ab : a ≠ b) (cd : c ≠ d) :
    (∃ f : Rule I X, Social f ∧ Pareto f ∧ Power f i a b ∧ Power f j c d) ↔
      a = c ∨ b = d := by
  constructor
  · rintro ⟨f,soc,pa,one,two⟩
    by_cases ac : a = c
    · exact .inl ac
    by_cases bd : b = d
    · exact .inr bd
    exact (rectangle ij ab cd ac bd pa one two soc).elim
  intro common
  let extra (p : Profile I X) (x y : X) :=
    (x = a ∧ y = b ∧ p i x y) ∨ (x = c ∧ y = d ∧ p j x y)
  let f : Rule I X := fun p x y => AllPrefer p x y ∨ extra p x y
  refine ⟨f,?_,fun _ _ _ _ h => .inl h,fun _ _ h => .inr (.inl ⟨rfl,rfl,h⟩),
    fun _ _ h => .inr (.inr ⟨rfl,rfl,h⟩)⟩
  intro p ok
  have compat : ∀ x y, extra p x y → ¬ AllPrefer p y x ∧ x ≠ y := by
    rintro x y (⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩)
    · exact ⟨fun g => (ok i).1.1 x ((ok i).1.2 _ _ _ h (g i)),ab⟩
    · exact ⟨fun g => (ok j).1.1 x ((ok j).1.2 _ _ _ h (g j)),cd⟩
  rcases common with win | lose
  · apply common_endpoint (a := a) (strict_pareto i ok) compat
    exact .inl fun _ _ h => h.elim And.left (fun t => t.1.trans win.symm)
  apply common_endpoint (a := b) (strict_pareto i ok) compat
  exact .inr fun _ _ h => h.elim (fun t => t.2.1) (fun t => t.2.1.trans lose.symm)

-- Sen's reading case.
inductive Book where
  | first
  | second
  | neither
open Book

def readers : Profile Bool Book := scored fun i s =>
  match i, s with
  | false, neither | true, first => 2
  | false, first | true, second => 1
  | false, second | true, neither => 0

theorem book_case {f : Rule Bool Book} (pa : Pareto f)
    (one : Controls f false first neither) (two : Controls f true second neither) :
    Ordered readers ∧ f readers neither first ∧ f readers first second ∧
      f readers second neither ∧ ¬ Chooses (f readers) := by
  have ok : Ordered readers := admissible _
  have a := one.2.2 _ ok (by show 1 < 2; decide)
  have b := two.2.1 _ ok (by show 0 < 1; decide)
  have c := pa _ ok first second (by intro i; cases i <;> simp [readers,scored])
  exact ⟨ok,a,c,b,cycle a b (fun _ => c) (fun h => (h rfl).elim)⟩

-- A bilateral repair on profiles with no external strict opposition
-- to the exercise of each private choice.
def Respected (p : Profile I X) (i : I) (x y : X) : Prop :=
  (p i x y → ∀ j, ¬ p j y x) ∧ (p i y x → ∀ j, ¬ p j x y)

def Unopposed : Rule I X :=
  fun p x y => (∃ i, p i x y) ∧ ∀ j, ¬ p j y x

theorem repair {p : Profile I X} (ok : Ordered p) (voter : I) :
    Chooses (Unopposed p) ∧ (∀ x y, AllPrefer p x y → Unopposed p x y) ∧
    (∀ i x y, Respected p i x y →
      (p i x y → Unopposed p x y) ∧ (p i y x → Unopposed p y x)) := by
  refine ⟨has_choice ?_,?_,fun i _ _ h =>
    ⟨fun a => ⟨⟨i,a⟩,h.1 a⟩,fun b => ⟨⟨i,b⟩,h.2 b⟩⟩⟩
  · refine ⟨?_,?_⟩
    · rintro x ⟨⟨i,h⟩,_⟩
      exact (ok i).1.1 x h
    rintro x y z ⟨⟨i,h⟩,hx⟩ ⟨_,hy⟩
    refine ⟨⟨i,?_⟩,fun j => (ok j).2 z y x (hy j) (hx j)⟩
    exact Classical.byContradiction fun ne => (ok i).2 x z y ne (hy i) h
  intro x y all
  exact ⟨⟨voter,all voter⟩,fun j h => (ok j).1.1 x ((ok j).1.2 _ _ _ (all j) h)⟩

-- Independent choices about two rooms. Agents disagree on the two
-- mixed states even though both personal choices are respected.
def rooms : Profile Bool (Bool × Bool) :=
  scored fun i x => if (if i then x.2 else x.1) then 1 else 0

theorem private_case :
    Ordered rooms ∧
    Respected rooms false (true,false) (false,false) ∧
    Respected rooms true (false,true) (false,false) ∧
    rooms false (true,false) (false,true) ∧ rooms true (false,true) (true,false) ∧
    Unopposed rooms (true,false) (false,false) ∧
    Unopposed rooms (false,true) (false,false) ∧ Chooses (Unopposed rooms) := by
  have ok : Ordered rooms := admissible _
  have r1 : Respected rooms false (true,false) (false,false) := by
    simp [Respected,rooms,scored,Bool.forall_bool]
  have r2 : Respected rooms true (false,true) (false,false) := by
    simp [Respected,rooms,scored,Bool.forall_bool]
  obtain ⟨choice,_,power⟩ := repair ok false
  exact ⟨ok,r1,r2,by simp [rooms,scored],by simp [rooms,scored],
    (power _ _ _ r1).1 (by simp [rooms,scored]),
    (power _ _ _ r2).1 (by simp [rooms,scored]), choice⟩

end Reconstruction

end Philosophy.Arguments.ParetianLiberal
end
