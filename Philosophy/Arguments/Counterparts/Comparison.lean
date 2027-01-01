module

public import Philosophy.Arguments.Counterparts.Reconstruction

/-!
# Lewis — Counterparts and accidental properties

Does this variation supply a counterexample to treating the indicated feature as intrinsic?
-/

@[expose] public section
namespace Philosophy.Arguments.Counterparts

namespace Comparison

open Reconstruction
variable {W A R : Type}
structure Block (W A R : Type) where
  live : W → A → Bool
  part : W → R
  feature : W → A → Bool

def scene (b : Block W A R) : Scene W A :=
  ⟨fun w x => b.live w x,fun w x _ => b.feature w x = true⟩
def overlap (b : Block W A R) := ∀ u v x,
  b.live u x → b.live v x → b.feature u x = b.feature v x
def generic (b : Block W A R) := ∀ u v x y,
  b.live u x → b.live v y → b.part u = b.part v → b.feature u x = b.feature v y
def specific (b : Block W A R) := ∀ u v x,
  b.live u x → b.part u = b.part v → (∃ y, b.live v y) →
  ∃ y, b.live v y ∧ b.feature u x = b.feature v y
def categorical (b : Block W A R) := ∀ w x y,
  b.live w x → b.live w y → b.feature w x = b.feature w y

theorem single_list (b : Block W A R) :
    overlap b ↔ ∀ w x i, ¬ Accidental (scene b) Eq w x i := by
  rw [← identity_iff,compatibility]
  constructor
  · intro h u v x _ hu hv
    exact iff_of_eq (congrArg (fun q => q = true) (h u v x hu hv))
  · intro h u v x hu hv
    have eq : b.feature u x = true ↔ b.feature v x = true := h u v x 0 hu hv
    cases a : b.feature u x <;> cases e : b.feature v x <;> simp_all

-- Within this pair the smaller world embeds in the larger.
-- A part label names a portion carried by that embedding or a distinct portion.
abbrev Site := Block Bool (Bool × Bool) Bool

def one (r : Bool → Bool) (occupant : Bool → Bool) (f : Bool → Bool) : Site :=
  ⟨fun w x => x == (occupant w,true),r,fun w _ => f w⟩
def old (_ : Bool) := false
def shape (w : Bool) := if w then 6 else 5
def hand := one old old (fun w => decide (shape w = 5))
def tallest := one old old (fun w => decide ((if w then 7 else 0) ≤ 6))
def unchanged := one old old (fun _ => true)
def counterpartOnly := one id id (fun w => decide (shape w = 5))
def origin := one old id (!·)
def pair (occupant : Bool → Bool) (f : Bool → Bool → Bool) : Site :=
  ⟨fun w x => x.1 == occupant w,old,fun w x => f w x.2⟩
def common := pair old (fun _ _ => true)
def status := pair old (fun _ x => x)
def reduced : Site := {status with live := fun w x => !x.1 && (!w || x.2)}
def newOnes := pair id (fun _ x => x)

theorem early :
    ¬ overlap hand ∧ ¬ overlap tallest ∧
    (shape false ≠ shape true ∧ overlap unchanged) ∧ overlap counterpartOnly ∧
    overlap origin ∧ overlap common ∧ overlap status ∧ overlap reduced ∧ overlap newOnes := by
  unfold overlap
  simp [Bool.forall_bool,hand,tallest,shape,unchanged,counterpartOnly,origin,common,status,reduced,newOnes,one,pair,old]
theorem generic_tests :
    ¬ generic hand ∧ ¬ generic tallest ∧ generic unchanged ∧ generic counterpartOnly ∧
    ¬ generic origin ∧ generic common ∧ ¬ generic status ∧ ¬ generic reduced ∧ ¬ generic newOnes := by
  unfold generic
  simp [Prod.forall,Bool.forall_bool,hand,tallest,shape,unchanged,counterpartOnly,origin,common,status,reduced,newOnes,one,pair,old]

theorem decomposition (b : Block W A R) :
    generic b ↔ specific b ∧ categorical b := by
  constructor
  · intro h
    refine ⟨?_,fun w x y l r => h w w x y l r rfl⟩
    rintro u v x l e ⟨y,r⟩
    exact ⟨y,r,h u v x y l r e⟩
  · rintro ⟨s,c⟩ u v x y l r e
    obtain ⟨z,p,q⟩ := s u v x l e ⟨y,r⟩
    exact q.trans (c v z y p r)

theorem specific_tests :
    ¬ specific hand ∧ ¬ specific tallest ∧ specific unchanged ∧ specific counterpartOnly ∧
    ¬ specific origin ∧ specific common ∧ specific status ∧ ¬ specific reduced ∧ specific newOnes := by
  unfold specific
  simp [Prod.forall, Prod.exists,Bool.forall_bool,hand,tallest,shape,
    unchanged,counterpartOnly,origin,common,status,reduced,newOnes,one,pair,old]

def keepBoth := pair old (fun w x => w || x)
def switch := pair old (fun w x => w != x)

theorem retained :
    ¬ overlap keepBoth ∧ ¬ specific keepBoth ∧ ¬ overlap switch ∧ specific switch := by
  unfold specific overlap
  simp [Prod.forall, Prod.exists,Bool.forall_bool,Bool.exists_bool,keepBoth,switch,pair,old]

def literal (b : Block W A R) (ext : W → W → Prop) :=
  ∀ u v x, ext u v → b.part u = b.part v → b.live u x → (∃ y, b.live v y) →
    (b.feature u x = true ↔ ∃ y, b.live v y ∧ b.feature v y = true)

def strictCopy (b : Block W A R) (ext : W → W → Prop) :=
  ∀ u v x y, ext u v → b.part u = b.part v → b.live u x → b.live v y →
    b.feature u x = b.feature v y

theorem literal_iff (b : Block W A R) (ext : W → W → Prop) (self : ∀ w, ext w w) :
    literal b ext ↔ strictCopy b ext := by
  constructor
  · intro h u v x y a e p q
    have f := (h u v x a e p ⟨y,q⟩).trans (h v v y (self _) rfl q ⟨y,q⟩).symm
    cases l : b.feature u x <;> cases r : b.feature v y <;> simp_all
  · rintro h u v x a e p ⟨y,q⟩
    constructor
    · exact fun g => ⟨y,q,(h _ _ _ _ a e p q).symm.trans g⟩
    · rintro ⟨z,t,g⟩
      exact (h _ _ _ _ a e p t).trans g

theorem unrestricted (b : Block W A R) :
    literal b (fun _ _ => True) ↔ generic b := by
  rw [literal_iff b _ (fun _ => trivial)]
  exact ⟨fun h u v x y p q e => h u v x y trivial e p q,
    fun h u v x y _ e p q => h u v x y p q e⟩

def enlarged := pair old (fun w x => !w || x)
def forward (u v : Bool) := u = false ∧ v = true

theorem restriction :
    literal enlarged forward ∧ ¬ strictCopy enlarged forward ∧ ¬ specific enlarged := by
  unfold literal strictCopy specific
  simp [forward,Prod.forall,Prod.exists,Bool.forall_bool,enlarged,pair,old]

theorem shared (b : Block W A R)
    (whole : ∀ u v x, b.live u x → b.live v x → b.part u = b.part v)
    (h : specific b) (s : categorical b) :
    ∀ w x i, ¬ Accidental (scene b) Eq w x i :=
  (single_list b).mp (fun u v x a d =>
    (decomposition b).mpr ⟨h,s⟩ u v x x a d (whole u v x a d))

end Comparison

end Philosophy.Arguments.Counterparts
end
