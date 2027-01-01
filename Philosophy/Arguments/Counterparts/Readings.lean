module

public import Philosophy.Arguments.Counterparts.Reconstruction

/-!
# Lewis — Counterparts and accidental properties

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Counterparts

/-!
## Alternative premises

Can a fixed modal vocabulary detect a second twin as a counterpart?
-/

namespace Alternatives
open Reconstruction
inductive P where | root | left | right | far deriving DecidableEq
open P

def home : P → Nat
  | root => 0
  | far => 2
  | _ => 1

def scene : Scene Nat P where
  atWorld w x := w = home x
  has _ x i := x = far ∧ i = 0

def link (extra branch : Bool) (x y : P) :=
  x = y ∨ (x = root ∧ (y = left ∨ (extra = true ∧ y = right))) ∨
  (branch = true ∧ x = right ∧ y = far)

def read (e b : Bool) (x : P) (p : Claim) := trueAt scene (link e b) (home x) x p

theorem step (e b : Bool) (x : P) (p : Claim) :
    read e b x (.may p) ↔ ∃ y, link e b x y ∧ read e b y p := by
  constructor
  · rintro ⟨v,y,h,l,t⟩
    change v = home y at h
    subst v
    exact ⟨y,l,t⟩
  · rintro ⟨y,l,t⟩
    exact ⟨home y,y,rfl,l,t⟩

def merge (x : P) := if x = right then left else x

theorem duplicate (p : Claim) (x : P) :
    read true false x p ↔ read false false (merge x) p := by
  induction p generalizing x with
  | test i =>
    change (x = far ∧ i = 0) ↔ (merge x = far ∧ i = 0)
    cases x <;> simp [merge]
  | neg _ ih => exact not_congr (ih x)
  | both _ _ ih jh => exact and_congr (ih x) (jh x)
  | may p ih =>
    rw [step,step]
    constructor
    · rintro ⟨y,l,t⟩
      exact ⟨merge y, by cases x <;> cases y <;> simp_all [link,merge],(ih y).mp t⟩
    · rintro ⟨y,l,t⟩
      rcases l with h | ⟨h,k|⟨k,_⟩⟩ | ⟨k,_⟩
      · subst y
        exact ⟨x,.inl rfl,(ih x).mpr t⟩
      · subst y
        have eq : x = root := by cases x <;> simp_all [merge]
        exact ⟨left,.inr (.inl ⟨eq,.inl rfl⟩),(ih left).mpr t⟩
      · cases k
      · cases k

theorem shallow (i : Nat) :
    read true true root (.may (.test i)) ↔ read false true root (.may (.test i)) := by
  rw [step,step]
  simp [read,trueAt,scene,link]

theorem nested :
    read true true root (.may (.may (.test 0))) ∧
    ¬ read false true root (.may (.may (.test 0))) := by
  simp only [step]
  constructor
  · exact ⟨right,.inr (.inl ⟨rfl,.inr ⟨rfl,rfl⟩⟩),far,.inr (.inr ⟨rfl,rfl,rfl⟩),rfl,rfl⟩
  · rintro ⟨x,h,y,k,t⟩
    change y = far ∧ _ at t
    cases x <;> simp_all [link]

theorem indistinguishable :
    Disjoint scene ∧ link true false root right ∧ ¬ link false false root right ∧
    ∀ p, read true false root p ↔ read false false root p := by
  refine ⟨fun _ _ _ a b => Eq.trans a (Eq.symm b),?_,?_,fun p => duplicate p root⟩ <;>
    simp [link]
end Alternatives

/-!
## Boundary case

When can a counterpart still represent someone once a second person is named?
-/

namespace Boundary
open Reconstruction
variable {A B : Type} (r : A → B → Prop)

def pair (x y : A) (a b : B) := r x a ∧ r y b
def repeated (x : A) (a b : B) := r x a ∧ a = b
def byBearer (x y : A) (a b : B) := pair r x y a b ∧ (x = y → a = b)
def exactPair (x y : A) (a b : B) := pair r x y a b ∧ (x = y ↔ a = b)

theorem same_slot (x : A) : ¬ ∃ a b, repeated r x a b ∧ a ≠ b :=
  fun ⟨_, _, h, n⟩ => n h.2

theorem independent :
    (∀ x y a b, pair r x y a b → (x = y ↔ a = b)) ↔
    (∀ x a b, r x a → r x b → a = b) ∧
    (∀ x y a, r x a → r y a → x = y) := by
  constructor
  · intro h
    exact ⟨fun x a b u v => (h x x a b ⟨u,v⟩).mp rfl,
           fun x y a u v => (h x y a a ⟨u,v⟩).mpr rfl⟩
  · rintro ⟨left,right⟩ x y a b ⟨u,v⟩
    exact ⟨fun e => left x a b u (e.symm ▸ v), fun e => right x y a u (e.symm ▸ v)⟩

def twins (_ : Unit) (_ : Bool) := True
def only (_ : Bool) (_ : Unit) := True
theorem split :
    pair twins () () false true ∧ ¬ byBearer twins () () false true ∧
    byBearer twins () () false false ∧ byBearer twins () () true true :=
  ⟨⟨trivial,trivial⟩, fun h => Bool.noConfusion (h.2 rfl),
    ⟨⟨trivial,trivial⟩,fun _ => rfl⟩, ⟨⟨trivial,trivial⟩,fun _ => rfl⟩⟩

theorem merge :
    byBearer only false true () () ∧
    ¬ ∃ a b, exactPair only false true a b := by
  refine ⟨⟨⟨trivial,trivial⟩,fun _ => rfl⟩, ?_⟩
  rintro ⟨a,b,h⟩
  exact Bool.noConfusion (h.2.mpr rfl)

/-- Can every unary link survive the addition of a second represented bearer? -/
def retains := ∀ x y a, r x a → (∃ b, r y b) → ∃ b, exactPair r x y a b
def exclusive := ∀ y a, r y a → (∀ b, r y b → b = a) → ∀ x, r x a → x = y

theorem boundary : retains r ↔ exclusive r := by
  constructor
  · intro keep y a h unique x k
    obtain ⟨b,t⟩ := keep x y a k ⟨a,h⟩
    exact t.2.mpr (unique b t.1.2).symm
  · intro reserve x y a h live
    by_cases eq : x = y
    · subst y
      exact ⟨a,⟨h,h⟩,⟨fun _ => rfl,fun _ => rfl⟩⟩
    · by_cases alt : ∃ b, r y b ∧ a ≠ b
      · obtain ⟨b,hb,d⟩ := alt
        exact ⟨b,⟨h,hb⟩,iff_of_false eq d⟩
      · have unique : ∀ b, r y b → b = a := by
          intro b hb
          exact Classical.byContradiction fun n => alt ⟨b,hb,Ne.symm n⟩
        obtain ⟨b,hb⟩ := live
        exact False.elim (eq (reserve y a ((unique b hb) ▸ hb) unique x h))

def shared (_ _ : Bool) := True
def scarce (x a : Bool) := x = false ∨ a = true

theorem contrast :
    retains shared ∧ ¬ retains scarce ∧
    exactPair scarce false true false true ∧ scarce false true ∧
    ¬ ∃ b, exactPair scarce false true true b := by
  have miss : ¬ ∃ b, exactPair scarce false true true b := by
    rintro ⟨b,h⟩
    have e : b = true := h.1.2.resolve_left (by decide)
    exact Bool.noConfusion (h.2.mpr e.symm)
  refine ⟨(boundary shared).mpr ?_, ?_, ⟨⟨Or.inl rfl, Or.inr rfl⟩, Iff.rfl⟩,
    Or.inl rfl, miss⟩
  · intro y a _ u
    exact Bool.noConfusion ((u false trivial).trans (u true trivial).symm)
  · intro keep
    exact miss (keep false true true (Or.inl rfl) ⟨true,Or.inr rfl⟩)

def family (x : Bool) (a : Bool × Bool) := x = a.1
def together (x y : Bool) (a b : Bool × Bool) := pair family x y a b ∧ a.2 = b.2
theorem sibling_test :
    exactPair family false true (false,false) (true,true) ∧
    ¬ together false true (false,false) (true,true) ∧
    ∀ x y a, family x a → ∃ b, together x y a b := by
  exact ⟨⟨⟨rfl,rfl⟩,iff_of_false (by decide) (by decide)⟩,
    fun h => Bool.noConfusion h.2, fun _ y a h => ⟨(y,a.2), ⟨h,rfl⟩, rfl⟩⟩

theorem copies {W : Type} (s : Scene W A) (u v : W) (x y : A) (a b : W × A)
    (ha : (splitScene s).atWorld v a) (hb : (splitScene s).atWorld v b)
    (p : pair counterpart (u,x) (u,y) a b) : x = y ↔ a = b := by
  have ex : x = a.2 := p.1
  have ey : y = b.2 := p.2
  exact ⟨fun eq => Prod.ext (ha.1.symm.trans hb.1) (ex.symm.trans (eq.trans ey)),
    fun eq => ex.trans ((congrArg Prod.snd eq).trans ey.symm)⟩

theorem hand :
    Intrinsic (splitScene indexed) ∧
    Accidental (splitScene indexed) counterpart false (false,()) 5 ∧
    trueAt (splitScene indexed) counterpart false (false,()) (.may (.test 6)) :=
  ⟨(split_laws indexed).2.1,humphrey.2.2.2⟩

end Boundary

/-!
## Related arguments

If personal and bodily representation agree about Humphrey here, may we combine their links
when judging what he could have been like?
-/

namespace Exchange

open Reconstruction Claim
variable {A W : Type}

def Only (s : Scene W A) (c : A → A → Prop) (x : A) (v : W) (a : A) :=
  s.atWorld v a ∧ c x a ∧ ∀ y, s.atWorld v y → c x y → y = a

def Switch (s : Scene W A) (p b : A → A → Prop) (x : A) (v : W) :=
  ∃ a d, Only s p x v a ∧ Only s b x v d ∧ a ≠ d

theorem same_respect (s : Scene W A) (r : A → A → Prop) (x : A) (v : W) :
    ¬ Switch s r r x v := by
  rintro ⟨a,d,m,n,e⟩
  exact e (n.2.2 _ m.1 m.2.1)

inductive Who where | original | mind | body | distant
  deriving DecidableEq
open Who

def home : Who → Nat
  | original => 0
  | mind | body => 1
  | distant => 2

def fingers (n : Nat) : Who → Nat
  | original | body => 5
  | mind => n
  | distant => 7

def testScene (n : Nat) : Scene Nat Who :=
  ⟨fun w x => home x = w,fun _ x i => fingers n x = i⟩

def person (x y : Who) := x = y ∨ (x = original ∧ y = mind) ∨ (x = mind ∧ y = original)
def bodily (x y : Who) :=
  x = y ∨ (x = body ∧ y = original) ∨ (x = original ∧ y = body) ∨ (x = mind ∧ y = distant)
def pool (p b : A → A → Prop) (x y : A) := p x y ∨ b x y

theorem two_respects (n : Nat) :
    Intrinsic (testScene n) ∧ Switch (testScene n) person bodily original 1 ∧
    ¬ ∃ a, Only (testScene n) (pool person bodily) original 1 a := by
  refine ⟨⟨fun x i => fingers n x = i,fun _ _ _ _ => Iff.rfl⟩,
    ⟨mind,body,⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩,⟨rfl,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),?_⟩,
    by decide⟩,?_⟩
  · intro y h k
    cases y <;> simp_all [testScene,person,home]
  · intro y h k
    cases y <;> simp_all [testScene,bodily,home]
  · rintro ⟨a,_,_,h⟩
    have m := h mind rfl (Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have b := h body rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
    exact (by decide : mind ≠ body) (m.trans b.symm)

def key (p : Bool) : Bool → Who
  | false => original
  | true => if p then mind else body

def route (p : Bool) := if p then person else bodily

theorem live_links (p u : Bool) (x : Who) :
    route p (key p u) x ↔ ∃ v, key p v = x := by
  cases p <;> cases u <;> cases x <;>
    simp [route,key,person,bodily,Bool.exists_bool]

def reading (n : Nat) (p : Bool) : Scene Bool Unit :=
  ⟨fun _ _ => True,fun w _ i => fingers n (key p w) = i⟩

theorem mirror (n : Nat) (p : Bool) (a : Claim) (u : Bool) :
    trueAt (testScene n) (route p) (home (key p u)) (key p u) a ↔
    trueAt (reading n p) Eq u () a := by
  induction a generalizing u with
  | test _ => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _)
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | may _ ih =>
    constructor
    · rintro ⟨w,x,h,r,t⟩
      obtain ⟨v,rfl⟩ := (live_links p u x).mp r
      change home (key p v) = w at h
      subst w
      exact ⟨v,(),trivial,rfl,(ih v).mp t⟩
    · rintro ⟨v,_,_,rfl,t⟩
      exact ⟨_,_,rfl,(live_links p u _).mpr ⟨v,rfl⟩,(ih v).mpr t⟩

theorem humphrey_again :
    (∀ a, trueAt (testScene 6) person 0 original a ↔
      trueAt (splitScene indexed) counterpart false (false,()) a) ∧
    Accidental (testScene 6) person 0 original 5 ∧
    ¬ Accidental (testScene 6) bodily 0 original 5 ∧
    ¬ Intrinsic indexed := by
  have e : reading 6 true = indexed := by
    unfold reading indexed
    congr 1
    funext w x i
    cases w <;> rfl
  refine ⟨fun a => ((mirror 6 true a false).trans ?_),
    ⟨rfl,rfl,1,mind,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩),by change 6 ≠ 5; decide⟩,
    ?_,humphrey.2.2.1⟩
  · rw [e]
    exact translation _ _ _ _
  · rintro ⟨_,_,w,x,_,r,t⟩
    obtain ⟨v,rfl⟩ := (live_links false false x).mp r
    cases v <;> exact t rfl

theorem hidden :
    (∀ a, trueAt (testScene 5) person 0 original a ↔
      trueAt (testScene 5) bodily 0 original a) ∧
    (∀ p, ¬ trueAt (testScene 5) (route p) 0 original (.may (.may (.test 7)))) ∧
    trueAt (testScene 5) (pool person bodily) 0 original (.may (.may (.test 7))) := by
  have e : reading 5 true = reading 5 false := by
    unfold reading
    congr 1
    funext w x i
    cases w <;> rfl
  refine ⟨fun a => (mirror 5 true a false).trans ?_,?_,
    ⟨1,mind,rfl,Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩)),
     2,distant,rfl,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))),rfl⟩⟩
  · rw [e]
    exact (mirror 5 false a false).symm
  · intro p h
    have a := (mirror 5 p (.may (.may (.test 7))) false).mp h
    obtain ⟨_,_,_,_,w,_,_,_,t⟩ := a
    change fingers 5 (key p w) = 7 at t
    cases p <;> cases w <;> contradiction

def Agree (s : Scene W A) (p b : A → A → Prop) :=
  ∀ u x, s.atWorld u x → ∀ a, trueAt s p u x a ↔ trueAt s b u x a

theorem global (s : Scene W A) (p b : A → A → Prop) :
    Agree s p b ↔ Agree s (pool p b) p ∧ Agree s (pool p b) b := by
  constructor
  · intro same
    have h : Agree s (pool p b) p := by
      intro u x live a
      induction a generalizing u x with
      | test _ => exact Iff.rfl
      | neg _ ih => exact not_congr (ih _ _ live)
      | both _ _ ih jh => exact and_congr (ih _ _ live) (jh _ _ live)
      | may a ih =>
        constructor
        · rintro ⟨v,y,e,(r|r),t⟩
          · exact ⟨v,y,e,r,(ih _ _ e).mp t⟩
          · exact (same _ _ live (.may a)).mpr
              ⟨v,y,e,r,(same _ _ e a).mp ((ih _ _ e).mp t)⟩
        · rintro ⟨v,y,e,r,t⟩
          exact ⟨v,y,e,Or.inl r,(ih _ _ e).mpr t⟩
    exact ⟨h,fun _ _ e a => (h _ _ e a).trans (same _ _ e a)⟩
  · exact fun h _ _ e a => (h.1 _ _ e a).symm.trans (h.2 _ _ e a)

def uniform : Scene Nat Who := ⟨fun w x => home x = w,fun _ _ i => i = 5⟩

theorem invisible :
    Switch uniform person bodily original 1 ∧
    Agree uniform (pool person bodily) person ∧ Agree uniform (pool person bodily) bodily := by
  refine ⟨(two_respects 5).2.1,(global _ _ _).mp ?_⟩
  suffices h : ∀ a u x v y, trueAt uniform person u x a ↔ trueAt uniform bodily v y a from
    fun u x _ a => h a u x u x
  intro a
  induction a with
  | test _ => exact fun _ _ _ _ => Iff.rfl
  | neg _ ih => exact fun u x v y => not_congr (ih u x v y)
  | both _ _ ih jh => exact fun u x v y => and_congr (ih u x v y) (jh u x v y)
  | may _ ih =>
    intro u x v y
    constructor
    · rintro ⟨w,z,_,_,h⟩
      exact ⟨_,y,rfl,Or.inl rfl,(ih w z _ y).mp h⟩
    · rintro ⟨w,z,_,_,h⟩
      exact ⟨_,x,rfl,Or.inl rfl,(ih _ x w z).mpr h⟩

end Exchange

end Philosophy.Arguments.Counterparts
end
