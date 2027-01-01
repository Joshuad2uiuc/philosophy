module

public import Philosophy.Arguments.ParetianLiberal.Readings
public import Philosophy.Arguments.ParetianLiberal.Comparison

/-!
# Sen — The impossibility of a Paretian liberal

Assign rights direction by direction. Either participant may veto the match against no match.
-/

@[expose] public section
namespace Philosophy.Arguments.ParetianLiberal

namespace Revision
open Comparison

open Reconstruction Book View
abbrev Order := Relation Book
def consensus (p : B) (w : Order) (x y : Book) := AllPrefer p x y ∧ w x y
def endorse (q : Bool) (w : Order) (x : Book) := q = false ∨ w x neither
def block (q : Bool) (w : Order) (x : Book) := q = true ∧ w neither x
def protect (p : B) (w : Order) (q : Bool) (r : Order) :=
  (∀ x y, consensus p w x y → r x y) ∧
  (p false neither first ∨ block q w first → r neither first) ∧
  (p false first neither ∧ endorse q w first → r first neither) ∧
  (p true neither second ∨ block q w second → r neither second) ∧
  (p true second neither ∧ endorse q w second → r second neither)
def loses (p : B) (w : Order) (q : Bool) := ∀ r, protect p w q r →
    ¬∃ x, Maximal r [first,second,neither] x
def solves (p : B) (w : Order) (q : Bool) :=
  ∃ r, protect p w q r ∧ Chooses r
def men (v : View) := go v (fixed false) (fixed false)
abbrev xyz := scored (fun _ : Unit => earlier true) ()
def xzy : Order := scored (fun _ : Unit => fun b =>
   match b with | first => 2 | neither => 1 | second => 0) ()

theorem men_same (v : View) : men v = ballots false false ∧ men v = readers := by
  have h : men v = ballots false false := by cases v <;> rfl
  exact ⟨h,h.trans original⟩
theorem people (v : View) :
    personal (men v) ∧ AllPrefer (men v) first second ∧ Ordered (men v) := by
  rw [(men_same v).1]
  have o := outcomes false false
  exact ⟨o.2.1,o.2.2.1.mpr ⟨rfl,rfl⟩,o.1⟩

theorem loop (v : View) (q : Bool) (w : Order) (x : w first second)
    (y : endorse q w second) : loses (men v) w q := by
  obtain ⟨p,a,_⟩ := people v
  rintro r ⟨t,n,_,_,s⟩ ⟨b,k,u⟩
  cases b
  · exact u neither (by simp) (n (.inl p.1))
  · exact u first (by simp) (t _ _ ⟨a,x⟩)
  exact u second (by simp) (s ⟨p.2,y⟩)

theorem inherited (v : View) :
    loses (men v) xyz false ∧ loses (men v) xzy false ∧
    consensus (men v) xyz first second ∧ consensus (men v) xzy first second := by
  have a : xyz first second := by simp [xyz,scored,earlier]
  have b : xzy first second := by simp [xzy,scored]
  exact ⟨loop v _ _ a (.inl rfl),loop v _ _ b (.inl rfl),
    ⟨(people v).2.1,a⟩,⟨(people v).2.1,b⟩⟩

theorem necessary (p : B) (w : Order) (b : Bool) :
    loses p w b → ¬solves p w b :=
  fun n ⟨_,h,c⟩ => n _ h (c _ (by simp))

theorem restore (v : View) (w : Order) (s : Strict w)
    (h : ¬(w first second ∧ w second neither)) : solves (men v) w true := by
  obtain ⟨p,_,a⟩ := people v
  have n : ¬men v false first neither :=
    fun t => (a false).1.1 _ ((a false).1.2 _ _ _ p.1 t)
  have m : ¬men v true neither second :=
    fun t => (a true).1.1 _ ((a true).1.2 _ _ _ p.2 t)
  by_cases j : w second neither
  · have e : ¬w first second := fun z => h ⟨z,j⟩
    refine ⟨ranking,⟨?_,fun _ => by unfold ranking; decide,fun t => (n t.1).elim,
      ?_,fun _ => by unfold ranking; decide⟩,has_choice ?_⟩
    · intro x y k
      cases x <;> cases y <;> first
        | exact ((a false).1.1 _ (k.1 false)).elim
        | exact (e k.2).elim
        | exact (n (k.1 false)).elim
        | exact (m (k.1 true)).elim
        | unfold ranking; decide
    · exact fun t => t.elim (fun z => (m z).elim)
        (fun z => (s.1 _ (s.2 _ _ _ j z.2)).elim)
    exact ⟨fun _ => Nat.lt_irrefl _,fun _ _ _ i t => Nat.lt_trans t i⟩
  have l : men v false neither second := by
    rw [(men_same v).1]
    simp [ballots,scored,earlier]
  exact ⟨men v false,⟨fun _ _ z => z.1 false,fun _ => p.1,
     fun z => z.1,fun _ => l,fun z => (j (z.2.resolve_left (by decide))).elim⟩,
     has_choice (a false).1⟩

theorem exact_cycle (v : View) (w : Order) (s : Strict w) :
    loses (men v) w true ↔ w first second ∧ w second neither := by
  refine ⟨fun n => ?_,fun h => loop _ _ _ h.1 (.inr h.2)⟩
  exact Classical.byContradiction fun h => necessary _ _ _ n (restore v w s h)

theorem split (v : View) :
    loses (men v) xyz true ∧ ¬loses (men v) xzy true ∧ solves (men v) xzy true := by
  have e : Strict xzy := (admissible _ ()).1
  have t := restore v xzy e (by simp [xzy,scored])
  exact ⟨loop _ _ _ (inherited v).2.2.1.2 (.inr (by simp [xyz,scored,earlier])),
    fun h => necessary _ _ _ h t,t⟩

theorem decline (v : View) (w : Order) (n : w neither second)
    (u : w first second) (r : Order) (h : protect (men v) w true r) :
    r neither first ∧ r neither second ∧ r first second ∧
    ∀ x, Maximal r [first,second,neither] x → x = neither := by
  have l := h.2.1 (.inl (people v).1.1)
  have m := h.2.2.2.1 (.inr ⟨rfl,n⟩)
  refine ⟨l,m,h.1 _ _ ⟨(people v).2.1,u⟩,fun x t => ?_⟩
  cases x
  · exact (t.2 neither (by simp) l).elim
  · exact (t.2 neither (by simp) m).elim
  rfl

theorem restricted (v : View) (w : Order) (s : Strict w)
    (n : w neither second) (u : w first second) :
    ∃ r, protect (men v) w true r ∧ Chooses r ∧
      Maximal r [first,second,neither] neither ∧ Maximal r [first,second] first := by
  obtain ⟨r,h,t⟩ := restore v w s (fun a => s.1 _ (s.2 _ _ _ a.2 n))
  obtain ⟨x,e⟩ := t [first,second,neither] (by simp)
  obtain ⟨y,l⟩ := t [first,second] (by simp)
  have a := decline v w n u r h
  have g := a.2.2.2 _ e
  subst x
  refine ⟨r,h,t,e,?_⟩
  have b := l.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at b
  rcases b with rfl|rfl
  · exact l
  exact (l.2 first (by simp) a.2.2.1).elim

theorem book (p : B) (r : Order) : protect p (p false) false r ↔ honors p r := by
  have k (x y : Book) : consensus p (p false) x y ↔ AllPrefer p x y :=
    ⟨And.left,fun h => ⟨h,h false⟩⟩
  simp [protect,honors,block,endorse,k]
theorem returned (p : B) : solves p (p false) false ↔ feasible p := by
  simp only [solves,feasible,book]
theorem panel (x y : Bool) :
    let p := ballots x y
    solves p (p false) false ↔ x = true ∨ y = true :=
  (returned _).trans (comparison _ _).1

abbrev zxy := scored (fun _ : Unit => earlier false) ()
def absolute (w : Order) (r : Order) := ∀ (m : List Book) x, w neither x → ¬Maximal r m x
theorem absent (v : View) :
    zxy neither first ∧ zxy neither second ∧
    (∃ r, protect (men v) zxy true r ∧ Chooses r ∧
      Maximal r [first,second,neither] neither ∧ Maximal r [first,second] first) ∧
    (∀ r, protect (men v) zxy true r → ∀ x, Maximal r [first,second] x → x = first) ∧
    (∀ r, Chooses r → ¬absolute zxy r) := by
  have e : zxy neither first := by simp [zxy,scored,earlier]
  have j : zxy neither second := by simp [zxy,scored,earlier]
  have k : zxy first second := by simp [zxy,scored,earlier]
  refine ⟨e,j,restricted _ _ (admissible _ ()).1 j k,?_,?_⟩
  · intro r t x a
    have l := a.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · rfl
    exact (a.2 first (by simp) (t.1 _ _ ⟨(people v).2.1,k⟩)).elim
  intro r t n
  obtain ⟨x,h⟩ := t [first,second] (by simp)
  have l := h.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl
  · exact n _ _ e h
  exact n _ _ j h

end Revision

end Philosophy.Arguments.ParetianLiberal
end
