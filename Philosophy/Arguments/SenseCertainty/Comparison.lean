module

public import Philosophy.Arguments.SenseCertainty.Reconstruction

/-!
# Hegel — Sense-certainty

A particular occasion may be available for a later inference even when its calendar date cannot
be recovered from the words.
-/

@[expose] public section
namespace Philosophy.Arguments.SenseCertainty

namespace Comparison
open Reconstruction Reconstruction.Moment
local instance (t : Moment) : Decidable (night t) := inferInstanceAs (Decidable (t ≠ noon))
abbrev File := Moment → Moment → Prop
abbrev Rule := File → Prop
def exactDate (f : File) := ∃ t, ∀ a b, f a b → a = t ∧ b = t
def classified (f : File) := ∀ a b, f a b → (night a ↔ night b)
def interchange (f : File) (allowed : (Moment → Prop) → Prop) :=
  ∀ a b, f a b → ∀ p, allowed p → (p a ↔ p b)
def byPhase (p : Moment → Prop) :=
  ∀ a b, (night a ↔ night b) → (p a ↔ p b)

theorem restricted (f : File) : classified f ↔ interchange f byPhase :=
  ⟨fun h a b mem _ p => p a b (h a b mem),
   fun h a b mem => h a b mem night (fun _ _ k => k)⟩

def independent (f : File) : File := fun a b => (∃ y, f a y) ∧ (∃ x, f x b)
def nights (a b : Moment) := night a ∧ night b
def shared (a b : Moment) := night a ∧ a = b
def one (x y : Moment) : File := fun a b => a = x ∧ b = y

theorem projections : independent shared = nights := by
  funext a b
  simp [independent,shared,nights]
structure Scene where
  openPair : File
  left : Moment
  right : Moment
  possible : openPair left right
abbrev View := Scene → Prop
def accept (w : Rule) (s : Scene) := w s.openPair

def compose (f g : File) : File := fun a c => ∃ b, f a b ∧ g b c
def consult : Scene := ⟨one firstNight (fresh.atTime firstNight noon),firstNight,noon,rfl,rfl⟩
def back : Scene := ⟨shared,firstNight,stored.atTime firstNight noon,by decide,rfl⟩
def two : Scene := ⟨nights,firstNight,earlierNight,by decide,by decide⟩
def luck : Scene := ⟨nights,firstNight,firstNight,by decide,by decide⟩
def chain : Scene := ⟨compose shared shared,firstNight,firstNight,firstNight,
  ⟨by decide,rfl⟩,by decide,rfl⟩
def dated (t : Moment) : Scene := ⟨one t t,t,t,rfl,rfl⟩
def identify := singlesOut (signed phase) firstNight

theorem double : compose shared shared = shared := by
  funext a b
  simp [compose,shared]
  rintro h rfl
  exact h

theorem fail_shared : ¬ exactDate shared := by
  rintro ⟨t,h⟩
  exact (by decide : firstNight ≠ earlierNight)
    ((h firstNight firstNight ⟨by decide,rfl⟩).1.trans
    (h earlierNight earlierNight ⟨by decide,rfl⟩).1.symm)

theorem fixed {f : File} (h : exactDate f) {a b : Moment} (p : f a b) : a = b := by
  obtain ⟨_,s⟩ := h
  exact (s a b p).1.trans (s a b p).2.symm

abbrev dateRule := accept exactDate
abbrev classRule := accept classified

theorem first :
    ¬ identify ∧ ¬ dateRule consult ∧ ¬ dateRule back ∧ ¬ dateRule two ∧
    ¬ dateRule luck ∧ ¬ dateRule chain ∧ ∀ t, dateRule (dated t) := by
  have n : ¬ exactDate nights :=
    fun h => (by decide : firstNight ≠ earlierNight) (fixed h two.possible)
  refine ⟨two_nights.1,fun h => (by decide : firstNight ≠ noon) (fixed h consult.possible),
    fail_shared,n,n,?_,fun t => ⟨t,fun _ _ h => h⟩⟩
  change ¬ exactDate (compose shared shared)
  rw [double]; exact fail_shared

theorem second :
    ¬ identify ∧ ¬ classRule consult ∧ classRule back ∧ classRule two ∧
    classRule luck ∧ classRule chain ∧ ∀ t, classRule (dated t) := by
  have n : classified nights := fun _ _ h => iff_of_true h.1 h.2
  have b : classified shared := fun _ _ h => by rw [h.2]
  refine ⟨two_nights.1,fun h => (h _ _ consult.possible).mp (by decide) rfl,b,n,n,?_,?_⟩
  · change classified (compose shared shared)
    rw [double]; exact b
  exact fun _ _ _ h => by rw [h.1,h.2]
def transfer (f : File) := ∀ a b, f a b → ∀ p : Moment → Prop, p b → p a

theorem joint (f : File) : transfer f ↔ ∀ a b, f a b → a = b :=
  ⟨fun h a b m => h a b m (fun t => t = b) rfl,fun h a b m _ p => (h a b m).symm ▸ p⟩

theorem criterion (f : File) : transfer (independent f) ↔ exactDate f := by
  rw [joint]
  constructor
  · intro h
    by_cases live : ∃ a b, f a b
    · obtain ⟨x,y,w⟩ := live
      have e := h x y ⟨⟨y,w⟩,⟨x,w⟩⟩
      exact ⟨x,fun a b m =>
        ⟨(h a y ⟨⟨b,m⟩,⟨x,w⟩⟩).trans e.symm,(h x b ⟨⟨y,w⟩,⟨a,m⟩⟩).symm⟩⟩
    exact ⟨noon,fun a b m => (live ⟨a,b,m⟩).elim⟩
  rintro ⟨t,h⟩ a b ⟨⟨y,m⟩,⟨x,n⟩⟩
  exact (h a y m).1.trans (h x b n).2.symm

theorem stitch {f g : File} (a : transfer f) (b : transfer g) : transfer (compose f g) := by
  rintro x z ⟨y,m,n⟩ p q
  exact a x y m p (b y z n p q)

abbrev linked := accept transfer
def actual (s : Scene) := ∀ p : Moment → Prop, p s.right → p s.left

theorem third :
    ¬ identify ∧ ¬ linked consult ∧ linked back ∧ ¬ linked two ∧
    ¬ linked luck ∧ linked chain ∧ ∀ t, linked (dated t) := by
  have n : ¬ transfer nights := by rw [← projections,criterion]; exact fail_shared
  have b := (joint shared).mpr fun _ _ h => h.2
  exact ⟨two_nights.1,fun h => (by decide : firstNight ≠ noon) ((joint _).mp h _ _ consult.possible),
    b,n,n,stitch b b,fun _ => (joint _).mpr fun _ _ h => h.1.trans h.2.symm⟩

theorem fourth :
    ¬ identify ∧ ¬ actual consult ∧ actual back ∧ ¬ actual two ∧
    actual luck ∧ actual chain ∧ ∀ t, actual (dated t) :=
  ⟨two_nights.1,fun h => (by decide : firstNight ≠ noon) (h (fun t => t = noon) rfl),
    fun _ x => x,fun h => (by decide : firstNight ≠ earlierNight)
      (h (fun t => t = earlierNight) rfl),fun _ x => x,fun _ x => x,fun _ _ x => x⟩

def copies (k : File) := compose (compose shared k) shared

theorem middle (k : File) :
    transfer (copies k) ↔ ∀ a b, night a → night b → k a b → a = b := by
  rw [joint]
  constructor
  · exact fun h a b na nb m => h a b ⟨b,⟨a,⟨na,rfl⟩,m⟩,nb,rfl⟩
  rintro h a b ⟨y,⟨x,⟨na,rfl⟩,m⟩,ny,rfl⟩
  exact h _ _ na ny m

theorem broken :
    classified nights ∧ ¬ transfer (copies nights) ∧
    (∀ x y, night x → night y → (transfer (copies (one x y)) ↔ x = y)) ∧
    copies nights firstNight earlierNight := by
  refine ⟨second.2.2.2.1,fun h => (by decide : firstNight ≠ earlierNight)
    ((middle _).mp h _ _ (by decide) (by decide) two.possible),?_,
    earlierNight,⟨firstNight,back.possible,two.possible⟩,by decide,rfl⟩
  intro x y nx ny
  rw [middle]
  exact ⟨fun h => h x y nx ny ⟨rfl,rfl⟩,fun e _ _ _ _ m =>
    m.1.trans (e.trans m.2.symm)⟩

theorem public_limit : ¬ ∃ r : Rule, ∀ s, accept r s ↔ actual s := by
  rintro ⟨r,h⟩
  exact fourth.2.2.2.1 ((h two).mp ((h luck).mpr fourth.2.2.2.2.1))
end Comparison

end Philosophy.Arguments.SenseCertainty
end
