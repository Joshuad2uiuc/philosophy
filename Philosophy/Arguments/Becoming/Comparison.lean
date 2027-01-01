module

public import Philosophy.Arguments.Becoming.Reconstruction

/-!
# Hegel — Being, nothing and becoming

If pure being vanishes while thinking continues, must their bearers be distinct?
-/

@[expose] public section
namespace Philosophy.Arguments.Becoming

namespace Comparison

inductive Mode where | independent | present | active
open Mode
abbrev Status := Mode → Prop
def basic (x : Status) :=
  (x independent → x present) ∧ (x active → x present)
def absolute (x : Status) := basic x ∧ (x present → x independent)
def forces (law : Status → Prop) (lost kept : Mode) :=
  ∀ x y, law x → law y → ¬x lost → y kept → x ≠ y

theorem criterion (law : Status → Prop) (a b : Mode) :
    forces law a b ↔ ∀ x, law x → x b → x a := by
  constructor
  · intro f x h b
    exact Classical.byContradiction (fun n => f x x h h n b rfl)
  · intro f x y hx _ ha hb e
    subst y
    exact ha (f x hx hb)

theorem witness (law : Status → Prop) (a b : Mode) (x : Status)
    (h : law x) (p : ¬x a) (q : x b) : ¬forces law a b :=
  fun f => f x x h h p q rfl

def noneHere : Status := fun _ => False
def allHere : Status := fun _ => True
def moment : Status := fun m => m = present
def engaged : Status := fun m => m ≠ independent
def quiet : Status := fun m => m ≠ active

theorem consistent {law : Status → Prop} (n : law noneHere) (y : law allHere)
    (a b : Mode) :
    (∃ x y, law x ∧ law y ∧ ¬x a ∧ y b ∧ x ≠ y) ∧
    (∃ x, law x ∧ ¬x independent ∧ ¬x independent) := by
  refine ⟨⟨noneHere,allHere,n,y,id,trivial,?_⟩,⟨noneHere,n,id,id⟩⟩
  intro e
  have h : allHere b := trivial
  rw [← e] at h
  exact h

theorem base (law : Status → Prop) (part : ∀ x, law x → basic x)
    (q : law quiet) :
    forces law independent independent ∧ forces law present independent ∧
    forces law present active ∧ forces law present present ∧
    ¬forces law active present := by
  simp only [criterion]
  exact ⟨fun _ _ h => h,fun x h => (part x h).1,fun x h => (part x h).2,
    fun _ _ h => h, fun f => f quiet q (fun e => by contradiction) rfl⟩

def usable (law : Status → Prop) :=
  law noneHere ∧ law allHere ∧ law quiet ∧ (∀ x, law x → basic x)
def common (law : Status → Prop) :=
  forces law independent independent ∧
  ¬(∀ x y, law x → law y → ¬x independent → ¬y independent → x ≠ y) ∧
  forces law present independent ∧ forces law present active ∧
  forces law present present ∧ ¬forces law active present

theorem result {law : Status → Prop} (h : usable law) : common law := by
  have t := base _ h.2.2.2 h.2.2.1
  exact ⟨t.1,fun f => f _ _ h.1 h.1 id id rfl, t.2⟩

theorem strict :
    usable absolute ∧ common absolute ∧
    forces absolute independent present ∧ forces absolute independent active := by
  have u : usable absolute := by simp [usable,absolute,basic,noneHere,allHere,quiet]; exact fun _ a b _ => ⟨a,b⟩
  exact ⟨u,result u,(criterion _ _ _).mpr (fun _ h => h.2),
    (criterion _ _ _).mpr (fun _ h a => h.2 (h.1.2 a))⟩

theorem indexed :
    usable basic ∧ common basic ∧
    ¬forces basic independent present ∧ ¬forces basic independent active := by
  have u : usable basic := by simp [usable,basic,noneHere,allHere,quiet]
  exact ⟨u,result u,
    witness _ _ _ moment (by simp [basic,moment]) (by simp [moment]) rfl,
    witness _ _ _ engaged (by simp [basic,engaged]) (fun h => h rfl)
      (by simp [engaged])⟩

theorem archived :
    Reconstruction.ForcesBoth Reconstruction.blank Reconstruction.Role.being Reconstruction.Role.nothing ∧
    ¬Reconstruction.OnContents Reconstruction.blank Reconstruction.pass := by
  have f := (Reconstruction.forces_both_iff Reconstruction.blank Reconstruction.Role.being Reconstruction.Role.nothing).mpr rfl
  exact ⟨f,(Reconstruction.movement_vs_substitution _ _ Reconstruction.distinct_roles.2.2.1).mp f⟩

def acting (x : Status) := basic x ∧ (x active → x independent)

theorem revised :
    usable acting ∧ common acting ∧
    ¬forces acting independent present ∧ forces acting independent active := by
  have u : usable acting := by
    simp [usable,acting,basic,noneHere,allHere,quiet]
    exact fun _ a b _ => ⟨a,b⟩
  exact ⟨u,result u,
    witness _ _ _ moment (by simp [acting,basic,moment]) (by simp [moment]) rfl,
    (criterion _ _ _).mpr (fun _ h => h.2)⟩

theorem cost (law : Status → Prop) (h : ∀ x, law x → basic x) :
    forces law independent active ↔ ∀ x, law x → acting x :=
  (criterion _ _ _).trans ⟨fun t x p => ⟨h x p,t x p⟩, fun t x p => (t x p).2⟩

def separates {I : Type} (law : Status → Prop) (a b : Mode) (i j : I) :=
  ∀ x y : I → Status, (∀ k, law (x k)) → (∀ k, law (y k)) →
    ¬x i a → y j b → x ≠ y

theorem contexts {I : Type} (law : Status → Prop) (u : usable law)
    (a b : Mode) (i j : I) :
    separates law a b i j ↔ i = j ∧ forces law a b := by
  classical
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro n
      let z := fun k => if i = k then noneHere else allHere
      have k : ∀ l, law (z l) := by
        intro l
        unfold z
        split
        · exact u.1
        · exact u.2.1
      exact h z z k k (by simp [z,noneHere]) (by simp [z,n,allHere]) rfl
    · intro x y hx hy p q e
      subst y
      exact h _ _ (fun _ => hx) (fun _ => hx) p q rfl
  · rintro ⟨rfl,g⟩ x y hx hy p q e
    subst y
    exact g _ _ (hx i) (hx i) p q rfl

def relay (bearer place : Bool) : Status := fun _ => bearer = place

theorem sequence :
    (∀ b i, acting (relay b i)) ∧ (∀ i, ∃ b, relay b i active) ∧
    (¬∃ b, ∀ i, relay b i active) ∧ relay false false active ∧
    ¬relay false true independent := by
  refine ⟨fun _ _ => ⟨⟨id,id⟩,id⟩,fun i => ⟨i,rfl⟩,?_,rfl,by simp [relay]⟩
  rintro ⟨b,h⟩
  exact Bool.noConfusion (Eq.trans (Eq.symm (h false)) (h true))

theorem same_act {I X : Type} (r : X → I → Status) (law : ∀ x i, acting (r x i))
    (fixed : X) (h : ∀ i, r fixed i active) (x : X) (i : I)
    (loss : ¬r x i independent) : x ≠ fixed :=
  fun e => by subst x; exact loss ((law fixed i).2 (h i))

end Comparison

end Philosophy.Arguments.Becoming
end
