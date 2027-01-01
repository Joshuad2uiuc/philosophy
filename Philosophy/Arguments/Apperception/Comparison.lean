module

public import Philosophy.Arguments.Apperception.Reconstruction

/-!
# Kant — Unity of apperception

Which representations must a subject be capable of bringing together in first-person thought?
-/

@[expose] public section
namespace Philosophy.Arguments.Apperception

namespace Comparison

open Reconstruction
variable {X : Type}

structure Episode (X : Type) where
  understanding : Prop
  occurs : X → Prop
  judgment : X → Prop
  reason : X → X → Prop

inductive Ground (d : Episode X) : X → Prop where
  | endPoint (x) : d.judgment x → Ground d x
  | earlier (x y) : d.reason x y → Ground d y → Ground d x

inductive Scope | all | cog
def due (d : Episode X) (s : Scope) (x : X) :=
  d.understanding ∧ d.occurs x ∧ (s = .all ∨ Ground d x)

def admits {E : Type} (d : Episode X) (s : Scope) (merge : Prop)
    (m : Access Unit E X) :=
  (∀ x, due d s x → Can m () x) ∧ (merge → Fuse m)

def licenses (d : Episode X) (s : Scope) (merge : Prop) (xs : List X) :=
  ∀ (E : Type) (_ : E) (m : Access Unit E X), admits d s merge m →
    ∃ e, ∀ x ∈ xs, m () e x

def exactAccess (d : Episode X) (s : Scope) : Access Unit Unit X :=
  fun _ _ x => due d s x

theorem live (d : Episode X) (s : Scope) (merge : Prop) :
    admits d s merge (exactAccess d s) :=
  ⟨fun _ h => ⟨(),h⟩,fun _ _ _ _ => ⟨(),fun _ h => h.elim id id⟩⟩

theorem coverage (d : Episode X) (s : Scope) (xs : List X) :
    licenses d s True xs ↔ ∀ x ∈ xs, due d s x := by
  constructor
  · intro h
    obtain ⟨_,k⟩ := h _ () _ (live d s True)
    exact k
  · intro h E seed m g
    obtain ⟨e,k⟩ := combine_list m (g.2 trivial) () seed xs
    exact ⟨e,fun x l => k x l (g.1 x (h x l))⟩

def lone (d : Episode X) (s : Scope) : Access Unit (Option X) X :=
  fun _ e x => due d s x ∧ e = some x

theorem distributive (d : Episode X) (s : Scope) (xs : List X) :
    licenses d s False xs ↔
    (∀ x ∈ xs, due d s x) ∧ ∀ x ∈ xs, ∀ y ∈ xs, x = y := by
  constructor
  · intro h
    have a : admits d s False (lone d s) :=
      ⟨fun _ q => ⟨_,q,rfl⟩,False.elim⟩
    obtain ⟨_,k⟩ := h _ none _ a
    exact ⟨fun x l => (k x l).1,fun x l y j =>
      Option.some.inj ((k x l).2.symm.trans (k y j).2)⟩
  · rintro ⟨h,u⟩ E seed m g
    cases xs with
    | nil => exact ⟨seed,by simp⟩
    | cons x xs =>
      obtain ⟨e,k⟩ := g.1 _ (h x (.head _))
      exact ⟨e,fun y l => u x (.head _) y l ▸ k⟩

inductive Token | x | y | j deriving DecidableEq
open Token

def rational (seen : List Token) (links : List (Token × Token)) : Episode Token :=
  ⟨True,fun a => a ∈ seen,fun a => a = j ∧ j ∈ seen,fun a b => (a,b) ∈ links⟩

def animalCase : Episode Token :=
  { rational [x] [] with understanding := False }

def trained : Episode Token := { rational [x,j] [] with judgment := fun _ => False }

def tests (s : Scope) (m : Prop) (good bad : Prop → Prop) :=
  let L := fun d xs => licenses d s m xs
  good (L (rational [j] []) [j]) ∧
  good (L (rational [x,j] [(x,j)]) [x,j]) ∧
  good (L (rational [x,y,j] [(x,y),(y,j)]) [x,y,j]) ∧
  bad (L (rational [x,y,j] [(y,j)]) [x,j]) ∧
  bad (L (rational [x] []) [x]) ∧
  ¬ L animalCase [x] ∧
  bad (L trained [x]) ∧
  good (L (rational [x,y,j] [(x,j),(y,j)]) [x,y,j])

theorem broad : tests .all True id id := by
  simp [tests,coverage,due,rational,animalCase,trained]

theorem start (d : Episode X) (a : X) (h : Ground d a) :
    d.judgment a ∨ ∃ b, d.reason a b := by
  cases h with
  | endPoint _ e => exact Or.inl e
  | earlier _ b l _ => exact Or.inr ⟨b,l⟩

theorem trigger (seen : List Token) (r : List (Token × Token))
    (alone : ∀ a, (x,a) ∉ r) : ¬ Ground (rational seen r) x := by
  intro g
  rcases start _ _ g with k|⟨a,h⟩
  · cases k.1
  · exact alone a h

theorem short (s : Scope) :
    licenses (rational [j] []) s False [j] ∧
    ¬ licenses (rational [x,j] [(x,j)]) s False [x,j] ∧
    ¬ licenses (rational [x,y,j] [(x,y),(y,j)]) s False [x,y,j] ∧
    ¬ licenses (rational [x,y,j] [(x,j),(y,j)]) s False [x,y,j] := by
  simp [distributive,due,rational]
  exact Or.inr (.endPoint _ rfl)

theorem causal_only (m : Prop) :
    ¬ licenses (rational [x,y,j] [(y,j)]) .cog m [x,j] ∧
    ¬ licenses (rational [x] []) .cog m [x] ∧ ¬ licenses animalCase .cog m [x] ∧
    ¬ licenses trained .cog m [x] := by
  have miss (seen links rest) (a : ∀ i, (x,i) ∉ links) :
      ¬ licenses (rational seen links) .cog m (x::rest) := by
    intro q
    obtain ⟨_,h⟩ := q _ () _ (live _ _ _)
    exact trigger _ _ a ((h x (.head _)).2.2.resolve_left (by intro e; cases e))
  refine ⟨miss _ _ _ (by simp),miss _ _ _ (by simp),?_,?_⟩
  · intro q
    obtain ⟨_,h⟩ := q _ () _ (live _ _ _)
    exact (h x (.head _)).1
  · intro q
    obtain ⟨_,h⟩ := q _ () _ (live _ _ _)
    have a := ((h x (.head _)).2.2.resolve_left (by intro e; cases e))
    rcases start _ _ a with k|⟨b,t⟩
    · exact k
    · cases t

theorem revised : tests .cog True id Not := by
  obtain ⟨a,b,c,d⟩ := causal_only True
  refine ⟨?_,?_,?_,a,b,c,d,?_⟩
  all_goals
    unfold id
    simp [coverage,due,rational]
  · exact .endPoint _ rfl
  ·
    exact ⟨.earlier x j ⟨rfl,rfl⟩ (.endPoint _ rfl),.endPoint _ rfl⟩
  · exact ⟨.earlier x y (Or.inl ⟨rfl,rfl⟩) (.earlier y j (Or.inr ⟨rfl,rfl⟩) (.endPoint _ rfl)),
      .earlier y j (Or.inr ⟨rfl,rfl⟩) (.endPoint _ rfl),.endPoint _ rfl⟩
  · exact ⟨.earlier x j (Or.inl ⟨rfl,rfl⟩) (.endPoint _ rfl),
      .earlier y j (Or.inr ⟨rfl,rfl⟩) (.endPoint _ rfl),.endPoint _ rfl⟩

def inside (d : Episode X) : Episode X :=
  { d with reason := fun a b => d.reason a b ∧ d.occurs a ∧ d.occurs b }

theorem unchanged (d : Episode X) (ok : ∀ a b, d.reason a b → d.occurs a ∧ d.occurs b) :
    inside d = d := by
  have e : (fun a b => d.reason a b ∧ d.occurs a ∧ d.occurs b) = d.reason :=
    funext fun a => funext fun b => propext ⟨And.left,fun t => ⟨t,ok a b t⟩⟩
  unfold inside
  rw [e]

theorem within (seen : List Token) (links : List (Token × Token))
    (mem : ∀ a b, (a,b) ∈ links → a ∈ seen ∧ b ∈ seen) :
    inside (rational seen links) = rational seen links := unchanged _ mem

def gap := rational [x,j] [(x,y),(y,j)]
def cycle := rational [x,y,j] [(x,y),(y,x)]

theorem isolated :
    licenses gap .cog True [x,j] ∧ ¬ licenses (inside gap) .cog True [x,j] ∧
    ¬ licenses cycle .cog True [x,j] := by
  have lose (d : Episode Token) (n : ¬ Ground d x) :
      ¬ licenses d .cog True [x,j] :=
    fun h => n (((coverage ..).mp h x (.head _)).2.2.resolve_left (by intro e; cases e))
  refine ⟨?_,lose _ ?_,lose _ ?_⟩
  · simp [coverage,due,gap,rational]
    exact ⟨.earlier x y (Or.inl ⟨rfl,rfl⟩) (.earlier y j (Or.inr ⟨rfl,rfl⟩)
      (.endPoint _ rfl)),.endPoint _ rfl⟩
  · intro h
    rcases start _ _ h with g|⟨b,t⟩
    · cases g.1
    · simp [inside,gap,rational] at t; rcases t with ⟨rfl,h⟩; simp at h
  · have last {a} (h : Ground cycle a) : a = j := by
      induction h with
      | endPoint _ e => exact e.1
      | earlier a b t _ ih => subst b; simp [cycle,rational] at t
    exact fun h => Token.noConfusion (last h)

end Comparison

end Philosophy.Arguments.Apperception
end
