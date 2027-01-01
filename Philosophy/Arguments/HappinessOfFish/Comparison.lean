module

public import Philosophy.Arguments.HappinessOfFish.Reconstruction

/-!
# Zhuangzi and Huizi — The happiness of fish

What can the observer know of these fish given accessible evidence of ease in their
environment?
-/

@[expose] public section
namespace Philosophy.Arguments.HappinessOfFish

namespace Comparison

open Reconstruction
structure Fish where
  easy : Bool
  secure : Bool
  joy : Bool

def happy (f : Fish) := f.easy = true
def enjoys (f : Fish) := f.joy = true
def atHome (f : Fish) := happy f ∧ f.secure = true
structure River where
  water : Nat → Fish
  land : Fish
  human : Bool
  onBridge : Bool

def qualifies (w : River) := happy (w.water 0)
def feels (w : River) := enjoys (w.water 0)
def analogy (w : River) :=
  atHome (w.water 0) ∧ atHome w.land ∧ enjoys w.land
def law (w : River) := ∀ i, atHome (w.water i) → enjoys (w.water i)
def unrestricted (_ : River) := True
def here (w : River) := analogy w → feels w

-- A common observation. True signals disclose that the given condition obtains.
def view (m p : River → Prop) (w : River) :=
  (w.onBridge,w.human,m w,p w)
def evident (m p q : River → Prop) :=
  ∀ w, m w → p w → K (view m p) q w

def free : Fish := ⟨true,true,true⟩
def blank : Fish := ⟨false,false,false⟩
def played : Fish := ⟨true,false,false⟩
def numb : Fish := ⟨true,true,false⟩
def same (f : Fish) : River := ⟨fun _ => f,free,true,true⟩
def scene := same free
def human (w : River) := w.human = true
def granted (w : River) := analogy w ∧ law w

theorem reduce (m p q : River → Prop) :
    evident m p q ↔ ∀ w, m w → p w → q w := by
  constructor
  · exact fun e w h t => factive _ _ _ (e w h t)
  · intro h w a b v e
    simp only [view,Prod.mk.injEq] at e
    exact h v (e.2.2.1.symm ▸ a) (e.2.2.2.symm ▸ b)

theorem instance_test (m : River → Prop) :
    evident m qualifies qualifies ∧ evident m granted feels ∧
    (∀ w, m w → analogy w → K (view m analogy)
      (K (view m analogy) qualifies) w) := by
  refine ⟨(reduce _ _ _).mpr (fun _ _ q => q),
    (reduce _ _ _).mpr (fun _ _ g => g.2 0 g.1.1),?_⟩
  intro w _ h v e u t
  have eq := t.trans e
  simp only [view,Prod.mk.injEq] at eq
  exact (eq.2.2.2.symm ▸ h : analogy u).1.1

inductive Being where | hui | zhuang | fish

abbrev Topic := Being → (River → Prop) → Prop
def barrier {V : Type} (about : Topic) (see : River → V) (w : River) :=
  ∀ a p, a ≠ Being.hui → about a p → ¬ K see p w

theorem species {V : Type} (about : Topic) (see : River → V) (w : River)
    (t : about Being.zhuang human) (h : K see human w) :
    ¬ barrier about see w :=
  fun b => b Being.zhuang human (by intro e; cases e) t h

def location (w : River) := w.onBridge = true
def modest (m : River → Prop) := ∀ w, law w → m w

theorem controls (m : River → Prop) (h : modest m) :
    m scene ∧ human scene ∧ granted scene ∧ location scene ∧
    ¬ K (view m location) qualifies scene ∧
    (K (view m human) human scene ∧ ¬ K (view m human) feels scene) ∧
    ¬ K (view m qualifies) feels scene := by
  have ok : m scene := h _ (fun _ _ => rfl)
  have b : m (same blank) := h _ (fun _ q => by cases q.1)
  have p : m (same played) := h _ (fun _ q => by cases q.2)
  refine ⟨ok,rfl,⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,fun _ _ => rfl⟩,rfl,
    ?_,⟨(reduce _ _ _).mpr (fun _ _ g => g) scene ok rfl,?_⟩,?_⟩
  · intro k
    have bad := k (same blank) (by simp [view,b,ok]; exact ⟨rfl,rfl,Iff.rfl⟩)
    cases bad
  · intro k
    have bad := k (same blank) (by simp [view,b,ok]; exact ⟨rfl,rfl,Iff.rfl⟩)
    cases bad
  · intro k
    have bad := k (same played) (by simp [view,p,ok]; exact ⟨rfl,rfl,Iff.rfl⟩)
    cases bad

theorem rival :
    ¬ K (view unrestricted analogy) feels scene ∧
    ¬ K (view unrestricted analogy) law scene ∧
    evident law analogy feels ∧ evident law analogy law := by
  have a : analogy (same numb) := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  have t : view unrestricted analogy (same numb) = view unrestricted analogy scene := rfl
  refine ⟨?_,?_,(reduce _ _ _).mpr (fun _ l h => l _ h.1),
    (reduce _ _ _).mpr (fun _ l _ => l)⟩
  · intro k
    cases k _ t
  · intro k
    cases k _ t 0 a.1

theorem coverage : modest unrestricted ∧ modest law ∧ modest here :=
  ⟨fun _ _ => trivial,fun _ p => p,fun _ p a => p _ a.1⟩

def other : River := {scene with water := fun i => if i = 0 then free else numb}

theorem deictic : evident here analogy feels ∧ ¬ K (view here analogy) law scene := by
  refine ⟨(reduce _ _ _).mpr (fun _ p a => p a),?_⟩
  intro k
  cases k other rfl 1 ⟨rfl,rfl⟩

def focus (w : River) (i : Nat) : River :=
  {w with water := fun j => if j = 0 then w.water i else if j = i then w.water 0 else w.water j}
def indifferent (m : River → Prop) := ∀ w i, m w → m (focus w i)
def pleased (w : River) := atHome w.land ∧ enjoys w.land

theorem shift (m : River → Prop) (symm : indifferent m) :
    evident m analogy feels ↔ evident m pleased law := by
  rw [reduce,reduce]
  constructor
  · intro h w r land i a
    exact h (focus w i) (symm w i r) ⟨a,land⟩
  · exact fun h w r a => h w r a.2 0 a.1

theorem marked : ¬ indifferent here := by
  intro h
  have bad := h other 1 (fun _ => rfl) ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  cases bad

def trained := view law analogy
def basic := view unrestricted analogy

theorem decisive (w : River) (h : analogy w) : K trained feels w ↔ law w := by
  constructor
  · intro k
    apply Classical.byContradiction
    intro miss
    let u : River := {w with water := fun _ => numb}
    have a : analogy u := ⟨⟨rfl,rfl⟩,h.2⟩
    have b : ¬ law u := by intro l; cases l 0 a.1
    have eq : trained u = trained w := by
      simp [trained,view,a,h,b,miss]
      exact ⟨rfl,rfl⟩
    cases k u eq
  · exact fun l => rival.2.2.1 w l h

theorem upgrade {V : Type} (v : River → V) (w : River) (a : K v analogy w) :
    K v (K trained feels) w ↔ K v law w :=
  ⟨fun h u e => (decisive u (a u e)).mp (h u e),
    fun h u e => (decisive u (a u e)).mpr (h u e)⟩

theorem one_expert :
    K basic (K trained qualifies) scene ∧ K trained feels scene ∧
    ¬ K basic (K trained feels) scene ∧ ¬ K basic (ignorant trained feels) scene := by
  have g : analogy scene := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  have a : K basic analogy scene :=
    (reduce _ _ _).mpr (fun _ _ h => h) scene trivial g
  have k : K trained feels scene := (decisive _ g).mpr (fun _ _ => rfl)
  refine ⟨?_,k,fun h => rival.2.1 ((upgrade _ _ a).mp h),fun h => h _ rfl k⟩
  intro v e u d
  have t : analogy v := a _ e
  simp only [trained,view,Prod.mk.injEq] at d
  exact (d.2.2.2.symm ▸ t : analogy u).1.1

end Comparison

end Philosophy.Arguments.HappinessOfFish
end
