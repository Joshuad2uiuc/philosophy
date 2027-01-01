module

public import Philosophy.Arguments.Conceivability.Reconstruction

/-!
# Anselm and Gaunilo — The greatest conceivable being

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Conceivability

/-!
## Alternative premises

Does an unsurpassable candidate have to be the only one?
-/

namespace Alternatives
open Reconstruction
variable {A : Type} (f : Field A) (k : A → Prop)
def directed (ge : A → A → Prop) :=
  ∀ x y, Eligible f k x → Eligible f k y →
    ∃ z, Eligible f k z ∧ ge z x ∧ ge z y

theorem rank (ge : A → A → Prop)
    (trans : ∀ a b c, ge a b → ge b c → ge a c)
    (strict : ∀ a b, f.greater a b ↔ ge a b ∧ ¬ ge b a)
    (join : directed f k ge) (x : A) (top : Maximal f k x) :
    ∀ y, Eligible f k y → ge x y := by
  intro y hy
  obtain ⟨z,hz,zx,zy⟩ := join x y top.1 hy
  apply trans x z y _ zy
  exact Classical.byContradiction fun h => top.2 ⟨z,hz,(strict z x).mpr ⟨zx,h⟩⟩

theorem identity (ge : A → A → Prop)
    (trans : ∀ a b c, ge a b → ge b c → ge a c)
    (strict : ∀ a b, f.greater a b ↔ ge a b ∧ ¬ ge b a)
    (join : directed f k ge) (anti : ∀ a b, ge a b → ge b a → a = b)
    (x y : A) (hx : Maximal f k x) (hy : Maximal f k y) : x = y :=
  anti _ _ (rank f k ge trans strict join x hx y hy.1)
    (rank f k ge trans strict join y hy x hx.1)

inductive Item where | low | left | right
open Item
def allItems (_ : Item) := True
def field : Field Item where
  conceived _ := True
  actual x := x ≠ low
  greater x y := x ≠ low ∧ y = low
  asReal x y := x = low ∧ y = left

theorem fork : Imagine field allItems ∧ Retain field allItems ∧ Premium field allItems ∧
    Eligible field allItems low ∧ ¬ field.actual low ∧
    Maximal field allItems left ∧ Maximal field allItems right ∧
    field.actual left ∧ field.actual right ∧ left ≠ right ∧
    ¬∃ x, ∀ y, y ≠ x → field.greater x y := by
  refine ⟨fun x _ h => ⟨left,trivial,Classical.byContradiction h,rfl⟩,
    fun _ _ _ _ _ _ => trivial, ?_, ⟨trivial,trivial⟩, fun h => h rfl,
    ⟨⟨trivial,trivial⟩, ?_⟩,⟨⟨trivial,trivial⟩,?_⟩,
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), ?_⟩
  · rintro x y _ _ _ ⟨hx,hy⟩
    exact ⟨(by rw [hy]; intro h; cases h),hx⟩
  · rintro ⟨_,_,_,e⟩; cases e
  · rintro ⟨_,_,_,e⟩; cases e
  · rintro ⟨x,h⟩
    cases x with
    | left => cases (h right (by intro e; cases e)).2
    | right => cases (h left (by intro e; cases e)).2
    | low => cases (h left (by intro e; cases e)).2

def tie (x y : Item) := y = low ∨ x ≠ low
def apart (x y : Item) := x = y ∨ field.greater x y

theorem contrast :
    (∀ x y, field.greater x y ↔ apart x y ∧ ¬ apart y x) ∧
    ¬directed field allItems apart ∧
    (∀ x y, field.greater x y ↔ tie x y ∧ ¬ tie y x) ∧
    (∀ x y z, tie x y → tie y z → tie x z) ∧
    directed field allItems tie ∧ tie left right ∧ tie right left := by
  refine ⟨?_,?_,?_,?_,fun _ _ _ _ => ⟨left,⟨trivial,trivial⟩,
    .inr (by intro h; cases h),.inr (by intro h; cases h)⟩,
    .inr (by intro h; cases h),.inr (by intro h; cases h)⟩
  · intro x y; cases x <;> cases y <;> simp [apart,field]
  · intro h
    obtain ⟨z,_,l,r⟩ := h left right ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    cases z <;> simp [apart,field] at *
  · intro x y; cases x <;> cases y <;> simp [tie,field]
  · intro x y z xy yz
    rcases xy with h | h
    · exact .inl (yz.resolve_right (fun n => n h))
    · exact .inr h

end Alternatives

/-!
## Boundary case

Does answering every finite comparison supply one unsurpassable candidate?
-/

namespace Boundary
open Reconstruction
variable {A : Type} (f : Field A) (kind : A → Prop)

def Ground : Prop :=
  (∃ x, Maximal f kind x) ∧ Imagine f kind ∧ Retain f kind ∧ Premium f kind

def Conclusion : Prop := ∃ x, Maximal f kind x ∧ f.actual x

theorem reductio (h : Ground f kind) :
    ∃ x, Maximal f kind x ∧ ¬¬ f.actual x := by
  obtain ⟨⟨x, top⟩, im, keep, up⟩ := h
  exact ⟨x, top, fun no => top.2 (improvement f kind im keep up x top.1 no)⟩

theorem stable (h : Ground f kind)
    (restore : ∀ x, Maximal f kind x → (¬¬ f.actual x) → f.actual x) :
    Conclusion f kind := by
  obtain ⟨x, top, nn⟩ := reductio _ _ h
  exact ⟨x, top, restore x top nn⟩

def answers (x : A) (tests : List A) : Prop :=
  Eligible f kind x ∧ ∀ y, y ∈ tests → Eligible f kind y → ¬ f.greater y x

theorem persistent (x : A) : (∀ tests, answers f kind x tests) ↔ Maximal f kind x := by
  constructor
  · intro h
    exact ⟨(h []).1, fun ⟨y,e,g⟩ => (h [y]).2 y (List.Mem.head _) e g⟩
  · exact fun h _ => ⟨h.1, fun y _ e g => h.2 ⟨y,e,g⟩⟩

theorem bound (tests : List Nat) : ∃ n : Nat, ∀ y, y ∈ tests → y ≤ n := by
  induction tests with
  | nil => exact ⟨0, fun _ m => by cases m⟩
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨a+n, ?_⟩
    intro y mem
    cases mem with
    | head => exact Nat.le_add_right _ _
    | tail _ m => exact Nat.le_trans (h y m) (Nat.le_add_left _ _)

theorem island :
    (∀ tests, ∃ x, answers openScale any x tests ∧ RicherThanActual openScale any x ∧
      ¬ openScale.actual x) ∧
    ¬ (∃ x, ∀ tests, answers openScale any x tests) ∧
    Imagine openScale any ∧ Retain openScale any ∧ Premium openScale any := by
  refine ⟨?_, ?_, lost_island.2.2.2.1, lost_island.2.2.2.2.1, lost_island.2.2.2.2.2.1⟩
  · intro tests
    obtain ⟨n,h⟩ := bound tests
    refine ⟨n+1, ⟨⟨trivial,trivial⟩, fun y m _ => Nat.not_lt.mpr
      (Nat.le_trans (h y m) (Nat.le_succ _))⟩, ⟨⟨trivial,trivial⟩, ?_⟩, Nat.succ_ne_zero _⟩
    intro y _ e
    change y = 0 at e
    subst y
    exact Nat.zero_lt_succ _
  · rintro ⟨x,h⟩
    exact lost_island.2.2.2.2.2.2 ⟨x,(persistent _ _ _).mp h⟩

def Menu (xs : List A) : Prop := ∀ tests, ∃ x, x ∈ xs ∧ answers f kind x tests

theorem challenges (xs : List A) :
    ∃ tests, ∀ x, x ∈ xs → answers f kind x tests → Maximal f kind x := by
  induction xs with
  | nil => exact ⟨[], fun _ m => by cases m⟩
  | cons a l ih =>
    obtain ⟨ts, h⟩ := ih
    by_cases d : ∃ y, Eligible f kind y ∧ f.greater y a
    · obtain ⟨y,e,g⟩ := d
      refine ⟨y::ts, ?_⟩
      intro x m ans
      cases m with
      | head => exact (ans.2 _ (List.Mem.head _) e g).elim
      | tail _ mem => exact h x mem ⟨ans.1, fun z hz => ans.2 z (List.Mem.tail _ hz)⟩
    · refine ⟨ts, ?_⟩
      intro x m ans
      cases m with
      | head => exact ⟨ans.1,d⟩
      | tail _ mem => exact h x mem ans

theorem menu_return (xs : List A) :
    Menu f kind xs ↔ ∃ x, x ∈ xs ∧ Maximal f kind x := by
  constructor
  · intro m
    obtain ⟨ts,h⟩ := challenges f kind xs
    obtain ⟨x,mx,a⟩ := m ts
    exact ⟨x,mx,h x mx a⟩
  · rintro ⟨x,mx,top⟩ ts
    exact ⟨x,mx,(persistent f kind x).mpr top ts⟩

theorem finite_return (xs : List A) (m : Menu f kind xs)
    (im : Imagine f kind) (keep : Retain f kind) (up : Premium f kind) :
    ∃ x, x ∈ xs ∧ Maximal f kind x ∧ f.actual x := by
  obtain ⟨x,mx,t⟩ := (menu_return f kind xs).mp m
  exact ⟨x,mx,t,(improvement_iff _ _).mp (improvement _ _ im keep up) x t⟩

def cap (P : Prop) : Field (Option Bool) where
  conceived _ := True
  actual x := match x with | none => False | some _ => P
  greater y x := x = none ∧ y ≠ none
  asReal x y := x = none ∧ y = some true

def allKinds (_ : Option Bool) : Prop := True

theorem tops (P : Prop) (b : Bool) : Maximal (cap P) allKinds (some b) :=
  ⟨⟨trivial,trivial⟩, fun ⟨_,_,g⟩ => by cases g.1⟩

theorem capped (P : Prop) (h : ¬¬ P) :
    Ground (cap P) allKinds ∧ (Conclusion (cap P) allKinds ↔ P) ∧
    Menu (cap P) allKinds [some false, some true] ∧
    ¬ (cap P).actual none ∧ (cap P).asReal none (some true) := by
  refine ⟨⟨⟨_,tops P true⟩, ?_, fun _ _ _ _ _ _ => trivial, ?_⟩, ?_, ?_, id, rfl, rfl⟩
  · intro x _ no
    cases x with
    | none => exact ⟨some true,trivial,rfl,rfl⟩
    | some _ => exact (h no).elim
  · intro x y _ _ _ e
    exact ⟨e.1, fun ny => by cases (e.2.symm.trans ny)⟩
  · constructor
    · rintro ⟨x,_,a⟩
      cases x with
      | none => exact False.elim a
      | some _ => exact a
    · exact fun p => ⟨_,tops P true,p⟩
  · exact fun ts => ⟨_,List.Mem.head _,(persistent _ _ _).mpr (tops P false) ts⟩

theorem logical_cost :
    (∀ (g : Field (Option Bool)), Ground g allKinds → Conclusion g allKinds) ↔
    (∀ P : Prop, (¬¬ P) → P) := by
  constructor
  · intro rule P h
    have c := capped P h
    exact c.2.1.mp (rule _ c.1)
  · exact fun recover g h => stable g allKinds h (fun _ _ => recover _)
end Boundary

/-!
## Related arguments

Does gain from a real object justify ranking a conception of it as real above the original
conception?
-/

namespace Exchange

open Reconstruction
variable {A P : Type} (f : Field A) (k : A → Prop)

def Exact (c d : P → Prop) := (∀ i, c i → d i) ∧ (∀ i, d i → c i)
def Added (c d : P → Prop) := ∃ i, d i ∧ ¬ c i

theorem determination (c d : P → Prop) (h : Exact c d) :
    c = d ∧ ¬ Added c d := by
  exact ⟨funext fun i => propext ⟨h.1 i,h.2 i⟩,fun ⟨i,e,n⟩ => n (h.2 i e)⟩

def Faithful (c : A → P → Prop) :=
  ∀ x y, f.asReal x y → Exact (c x) (c y)

theorem parity (c : A → P → Prop) (h : Faithful f c)
    (compare : ∀ x y, c x = c y → ¬ f.greater y x)
    (im : Imagine f k) :
    Premium f k ↔ ∀ x, Eligible f k x → f.actual x := by
  constructor
  · intro up x e
    apply Classical.byContradiction
    intro no
    obtain ⟨y,l,r⟩ := im x e no
    exact compare x y (determination _ _ (h x y r)).1 (up x y e no l r)
  · exact fun a x _ e n => False.elim (n (a x e))

-- Two presentation tokens of each mode. The second coordinate avoids self-targets.
abbrev Bill := Bool × Bool
def face (_ : Bill) (v : Nat) := v = 100
def cash (x : Bill) : Nat := if x.1 then 100 else 0
def bills (_ : Bill) := True
def ledger (rel split : Bool) : Field Bill where
  conceived _ := True
  actual x := split = true ∧ x.1 = true
  greater y x := rel = true ∧ cash x < cash y
  asReal x y := y = (true,!x.2)

theorem holdings (r s : Bool) :
    Faithful (ledger r s) face ∧ Imagine (ledger r s) bills ∧
    Retain (ledger r s) bills ∧
    (∀ x, ¬ (ledger r s).asReal x x) ∧
    (∀ i, (ledger r s).asReal (false,i) (true,!i) ∧
      cash (false,i) + 100 = cash (true,!i)) ∧
    Maximal (ledger r s) bills (true,true) ∧ ¬ (ledger r s).actual (false,true) := by
  refine ⟨fun _ _ _ => ⟨fun _ h => h,fun _ h => h⟩,
    fun x _ _ => ⟨_,trivial,rfl⟩,fun _ _ _ _ _ _ => trivial,?_,
    fun _ => ⟨rfl,rfl⟩,⟨⟨trivial,trivial⟩,?_⟩,fun h => Bool.noConfusion h.2⟩
  · rintro ⟨a,b⟩ e
    have t : b = !b := congrArg Prod.snd e
    cases b <;> contradiction
  · rintro ⟨⟨a,b⟩,_,_,h⟩
    cases a <;> simp [cash] at h

-- The item must both exist and be held for it to contribute to this account.
def account (s held : Bool) (x : Bill) : Nat :=
  if s && x.1 && held then 100 else 0

def Result := ∃ x, Maximal f k x ∧ f.actual x

theorem flat (s : Bool) :
    ¬ Premium (ledger false s) bills ∧
    (∀ x, ¬ (ledger false s).greater (true,true) x) := by
  obtain ⟨h,im,_,_,_,_,no⟩ := holdings false s
  have tie : ∀ x y, ¬ (ledger false s).greater y x :=
    fun _ _ z => Bool.noConfusion z.1
  exact ⟨fun up => no ((parity _ _ face h (fun x y _ => tie x y) im).mp up _
    ⟨trivial,trivial⟩),fun _ => tie _ _⟩

theorem paper :
    (ledger true false).greater (true,false) (false,true) ∧
    (ledger true false).asReal (true,false) (true,true) ∧
    ¬ Premium (ledger true false) bills ∧ ¬ Result (ledger true false) bills ∧
    account false true (true,false) = 0 ∧ account true false (true,false) = 0 ∧
    account true true (true,false) = 100 := by
  have absent : ∀ x, ¬ (ledger true false).actual x := fun _ h => Bool.noConfusion h.1
  refine ⟨⟨rfl,by decide⟩,rfl,?_,fun ⟨x,_,h⟩ => absent x h,rfl,rfl,rfl⟩
  intro up
  have g := up (true,false) (true,true) ⟨trivial,trivial⟩ (absent _) trivial rfl
  exact Nat.lt_irrefl 100 g.2

theorem paid :
    Premium (ledger true true) bills ∧ Result (ledger true true) bills ∧
    (ledger true true).asReal (false,true) (true,false) ∧
    ¬ (ledger true true).actual (false,true) ∧ (ledger true true).actual (true,false) := by
  obtain ⟨_,im,keep,_,_,top,no⟩ := holdings true true
  have up : Premium (ledger true true) bills := by
    rintro ⟨a,b⟩ y _ h _ e
    change y = _ at e
    subst y
    cases a
    · exact ⟨rfl,by change 0 < 100; decide⟩
    · exact (h ⟨rfl,rfl⟩).elim
  exact ⟨up,proslogion _ _ ⟨_,top⟩ im keep up,rfl,no,rfl,rfl⟩

-- Two scores belong to one candidate. Moving the comparison back into
-- the ranking of conceivable rivals is a further requirement.
def Transport (x : A) (now would : A → Nat) :=
  ∀ y, Eligible f k y → f.asReal x y → now x < would y → f.greater y x

theorem local_return (x : A) (top : Maximal f k x)
    (now would : A → Nat) (send : Transport f k x now would)
    (gain : ¬ f.actual x → ∃ y, Eligible f k y ∧ f.asReal x y ∧ now x < would y) :
    f.actual x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨y,e,r,l⟩ := gain no
  exact top.2 ⟨y,e,send y e r l⟩

theorem switch :
    let x := (true,true)
    let y := (true,false)
    Maximal (ledger true false) bills x ∧ ¬ (ledger true false).actual x ∧
    Eligible (ledger true false) bills y ∧ (ledger true false).asReal x y ∧
    account false true x < account true true y ∧
    ¬ Transport (ledger true false) bills x (account false true) (account true true) := by
  have top := (holdings true false).2.2.2.2.2.1
  have no : ¬ (ledger true false).actual (true,true) := fun h => Bool.noConfusion h.1
  exact ⟨top,no,⟨trivial,trivial⟩,rfl,by decide,fun send =>
    no (local_return _ _ _ top _ _ send (fun _ => ⟨(true,false),⟨trivial,trivial⟩,rfl,by decide⟩))⟩

-- An alternative conclusion from requiring every successive realization to improve.
theorem repeated (im : Imagine f k) (keep : Retain f k) (up : Premium f k)
    (same : ∀ x y, f.asReal x y → f.actual y → f.actual x)
    (room : A → Nat)
    (cost : ∀ x y, f.asReal x y → f.greater y x → room y < room x)
    (x : A) (e : Eligible f k x) : f.actual x := by
  suffices h : ∀ n z, room z < n → Eligible f k z → f.actual z from
    h _ _ (Nat.lt_succ_self _) e
  intro n
  induction n with
  | zero => exact fun z b => (Nat.not_lt_zero _ b).elim
  | succ n ih =>
    intro z b hz
    apply Classical.byContradiction
    intro no
    obtain ⟨y,h,r⟩ := im _ hz no
    have lt := cost _ _ r (up _ _ hz no h r)
    exact no (same _ _ r (ih y (by omega) ⟨keep _ _ hz no h r,h⟩))

def series : Field (Option Nat) where
  conceived _ := True
  actual x := x = none
  greater y x := match x,y with
    | none,_ => False
    | some _,none => True
    | some i,some j => i < j
  asReal x y := y = x.map Nat.succ

def all (_ : Option Nat) := True

theorem unlimited :
    Faithful series (fun x p => x.isSome = p) ∧
    (∀ x y, series.asReal x y → series.actual y → series.actual x) ∧
    Imagine series all ∧ Retain series all ∧ Premium series all ∧ Result series all ∧
    (∀ n, ¬ series.actual (some n)) ∧
    ¬ ∃ room : Option Nat → Nat, ∀ x y, series.asReal x y → series.greater y x →
      room y < room x := by
  have same : ∀ x y, series.asReal x y → series.actual y → series.actual x := by
    rintro (_|i) y e <;> simp_all [series]
  have im : Imagine series all := fun x _ _ => ⟨_,trivial,rfl⟩
  have keep : Retain series all := fun _ _ _ _ _ _ => trivial
  have up : Premium series all := by
    rintro (_|i) y _ n _ e
    · exact (n rfl).elim
    · change y = some (i+1) at e
      subst y
      exact Nat.lt_succ_self _
  have no : ∀ n, ¬ series.actual (some n) := fun _ h => by cases h
  refine ⟨?_,same,im,keep,up,⟨none,⟨⟨trivial,trivial⟩,fun ⟨_,_,h⟩ => h⟩,rfl⟩,no,?_⟩
  · rintro (_|i) y e <;> simp_all [series,Exact]
  · rintro ⟨room,c⟩
    exact no 0 (repeated _ _ im keep up same room c _ ⟨trivial,trivial⟩)

theorem local_only :
    Result (ledger false true) bills ∧ ¬ Premium (ledger false true) bills ∧
    Maximal (ledger false true) bills (false,true) ∧ ¬ (ledger false true).actual (false,true) ∧
    Transport (ledger false true) bills (true,true) cash cash := by
  obtain ⟨_,_,_,_,_,top,no⟩ := holdings false true
  have send : Transport (ledger false true) bills (true,true) cash cash := by
    rintro ⟨a,b⟩ _ _ h
    cases a <;> simp [cash] at h
  have a := local_return _ _ _ top _ _ send (fun h => (h ⟨rfl,rfl⟩).elim)
  exact ⟨⟨_,top,a⟩,(flat true).1,⟨⟨trivial,trivial⟩,
    fun ⟨_,_,h⟩ => Bool.noConfusion h.1⟩,no,send⟩

end Exchange

end Philosophy.Arguments.Conceivability
end
