module

public import Philosophy.Arguments.Conceivability.Reconstruction
import Philosophy.Logic.Paths

/-!
# Anselm and Gaunilo — The greatest conceivable being

Do the possibility of existence and the principle that existence is impossible or necessary
imply existence at the designated situation x?
-/

@[expose] public section
namespace Philosophy.Arguments.Conceivability

namespace Comparison

open Reconstruction

variable {W : Type}

abbrev Frame (W : Type) := W → W → Prop
def may (r : Frame W) (p : W → Prop) (x : W) := ∃ y, r x y ∧ p y
def must (r : Frame W) (p : W → Prop) (x : W) := ∀ y, r x y → p y
def fixed (r : Frame W) (p : W → Prop) (x : W) := ¬ may r p x ∨ must r p x

def here (r : Frame W) (x : W) := ∀ p, may r p x → fixed r p x → p x
def throughout (r : Frame W) (x : W) :=
  ∀ p, may r p x → (∀ y, fixed r p y) → p x
def everywhere (r : Frame W) (x : W) :=
  ∀ p, (∀ y, may r p y) → (∀ y, fixed r p y) → p x

theorem local_test (r : Frame W) (x : W) (live : ∃ y, r x y) :
    here r x ↔ r x x := by
  constructor
  · intro h
    obtain ⟨y,e⟩ := live
    exact h (r x) ⟨y,e,e⟩ (Or.inr fun _ a => a)
  · intro e p m f
    exact (f.resolve_left (fun a => a m)) _ e

inductive Linked (r : Frame W) (x : W) : W → Prop where
  | refl : Linked r x x
  | step {b c y} : Linked r x b → r y b → r y c → Linked r x c

theorem connection (r : Frame W) (x : W) :
    throughout r x ↔ ∀ y, r x y → Linked r y x := by
  constructor
  · intro h y e
    apply h (Linked r y) ⟨y,e,.refl⟩
    intro v
    by_cases k : may r (Linked r y) v
    · obtain ⟨z,a,b⟩ := k
      exact Or.inr fun _ edge => .step b a edge
    exact Or.inl k
  · rintro h p ⟨y,e,b⟩ f
    have walk (z : W) (g : Linked r y z) : p z := by
      induction g with
      | refl => exact b
      | @step a c v _ l m ih =>
        exact (f v).resolve_left (fun t => t ⟨a,l,ih⟩) c m
    exact walk x (h y e)

def serial (r : Frame W) := ∀ x, ∃ y, r x y

theorem global_test (r : Frame W) (x : W) (h : serial r) :
    everywhere r x ↔ ∃ y, r y x := by
  constructor
  · intro valid
    refine valid (fun t => ∃ u, r u t) ?_ (fun _ => .inr fun _ e => ⟨_,e⟩)
    intro v
    obtain ⟨z,k⟩ := h v
    exact ⟨z,k,v,k⟩
  · rintro ⟨y,e⟩ p a b
    exact (b y).resolve_left (fun t => t (a y)) x e

def reading (p : W → Prop) (x : W) : Field Unit where
  conceived _ := True
  actual _ := p x
  greater _ _ := False
  asReal _ _ := True

theorem understanding (p : W → Prop) (x : W) :
    Maximal (reading p x) allUnits () ∧
    (Improve (reading p x) allUnits ↔ p x) := by
  have h : Maximal (reading p x) allUnits () := ⟨⟨trivial,trivial⟩,fun ⟨_,_,f⟩ => f⟩
  exact ⟨h,(improvement_iff _ _).trans ⟨fun f => f () h,fun z _ _ => z⟩⟩

theorem consistent (r : Frame W) (s : serial r) :
    ∀ x, may r (fun _ => True) x ∧ fixed r (fun _ => True) x := by
  intro x
  obtain ⟨y,e⟩ := s x
  exact ⟨⟨y,e,trivial⟩,Or.inr fun _ _ => trivial⟩

def fourth (r : Frame W) (p : W → Prop) (x : W) := ¬p x → ¬may r p x

theorem hidden (r : Frame W) (x : W) :
    (∀ p, fixed r p x → fourth r p x) ↔ here r x := by
  constructor
  · intro h p a b
    exact Classical.byContradiction fun n => h p b n a
  · intro h p a b c
    exact b (h p c a)

theorem no_start (r : Frame W) (x : W) (h : ¬∃ y, r x y) :
    here r x ∧ (∀ p, fourth r p x) ∧ ¬(∃ p, may r p x ∧ fixed r p x) := by
  refine ⟨fun _ ⟨y,e,_⟩ _ => False.elim (h ⟨y,e⟩),
    fun _ _ ⟨y,e,_⟩ => h ⟨y,e⟩, fun ⟨_,⟨y,e,_⟩,_⟩ => h ⟨y,e⟩⟩

theorem lift_first (r : Frame W) (x : W) (h : here r x) :
    throughout r x := fun p a b => h p a (b x)

theorem lift_second (r : Frame W) (x : W) (h : throughout r x) :
    everywhere r x := fun p a b => h p (a x) b

theorem transfer (r : Frame W) (x : W) (loops : ∀ y, r y y) :
    serial r ∧ here r x ∧ throughout r x ∧ everywhere r x ∧
    (∀ p, fixed r p x → fourth r p x) := by
  have s : serial r := fun y => ⟨y,loops y⟩
  have h := (local_test r x (s x)).mpr (loops x)
  have t := lift_first r x h
  exact ⟨s,h,t,lift_second r x t,(hidden r x).mpr h⟩

def actual (i j : Bool) := i = false ∨ j = true
def forward (_ j : Bool) := j = true
def circle (i j : Bool) := i ≠ j
def shared (i j : Bool) := i = true ∨ j = true

theorem reflexive :
    serial actual ∧ here actual false ∧ throughout actual false ∧
    everywhere actual false ∧ (∀ p, fixed actual p false → fourth actual p false) :=
  transfer _ _ (by intro y; cases y <;> simp [actual])

theorem failure (r : Frame W) (x : W) (s : serial r) (h : ¬∃ y, r y x) :
    ¬here r x ∧ ¬throughout r x ∧ ¬everywhere r x := by
  have n : ¬everywhere r x := fun e => h ((global_test r x s).mp e)
  have m : ¬throughout r x := fun e => n (lift_second _ _ e)
  exact ⟨fun e => m (lift_first _ _ e),m,n⟩

theorem missed :
    serial forward ∧ (¬here forward false ∧ ¬throughout forward false ∧
    ¬everywhere forward false) ∧
    ∃ p, fixed forward p false ∧ ¬fourth forward p false := by
  have s : serial forward := fun _ => ⟨true,rfl⟩
  refine ⟨s,failure _ _ s (by simp [forward]),fun i => i = true,
    Or.inr (fun _ e => e),?_⟩
  exact fun t => t (by decide) ⟨true,rfl,rfl⟩

theorem shared_result :
    serial shared ∧ ¬here shared false ∧ throughout shared false ∧ everywhere shared false := by
  have s : serial shared := fun _ => ⟨true,Or.inr rfl⟩
  have t : throughout shared false := by
    apply (connection _ _).mpr
    exact fun y _ => .step (y := true) .refl (Or.inl rfl) (Or.inl rfl)
  exact ⟨s,fun h => (by simp [shared] : ¬shared false false)
    ((local_test _ _ (s _)).mp h),t,lift_second _ _ t⟩

theorem single (r : Frame W) (x : W) (s : serial r) (pre : ∃ y, r y x)
    (nl : ¬r x x) (det : ∀ a b c, r a b → r a c → b = c) :
    ¬here r x ∧ ¬throughout r x ∧ everywhere r x := by
  have n : ¬throughout r x := by
    intro h
    obtain ⟨y,e⟩ := s x
    apply nl
    apply h (r x) ⟨y,e,e⟩
    intro i
    by_cases k : may r (r x) i
    · obtain ⟨z,a,b⟩ := k
      exact Or.inr fun t f => (det i z t a f) ▸ b
    exact Or.inl k
  exact ⟨fun e => n (lift_first _ _ e),n,(global_test _ _ s).mpr pre⟩

theorem cycle :
    serial circle ∧ ¬here circle false ∧ ¬throughout circle false ∧ everywhere circle false := by
  have s : serial circle := fun i => ⟨!i,by cases i <;> simp [circle]⟩
  exact ⟨s,single _ _ s ⟨true,by unfold circle; decide⟩ (fun e => e rfl)
    (by intro i j k; cases i <;> cases j <;> cases k <;> simp [circle])⟩

inductive Place where
  | x | y | z
  deriving DecidableEq
open Place

def link : Place → Place
  | x | y => y
  | z => x

def outside (a b : Place) := link a = b
def missing (a b : Place) := a ≠ b ∧ b ≠ x

theorem remote :
    serial outside ∧ ¬here outside x ∧ ¬throughout outside x ∧ everywhere outside x := by
  have s : serial outside := fun i => ⟨_,rfl⟩
  exact ⟨s,single _ _ s ⟨z,rfl⟩ (by simp [outside,link])
    (fun _ _ _ a b => a.symm.trans b)⟩

theorem without :
    serial missing ∧ ¬here missing x ∧ ¬throughout missing x ∧ ¬everywhere missing x := by
  have s : serial missing := by
    intro i
    cases i
    · exact ⟨y,by unfold missing; decide⟩
    · exact ⟨z,by unfold missing; decide⟩
    · exact ⟨y,by unfold missing; decide⟩
  exact ⟨s,failure _ _ s (by simp [missing])⟩

inductive Reach (r : Frame W) (w : W) : W → Prop where
  | root : Reach r w w
  | more {a b} : Reach r w a → r a b → Reach r w b

def generated (r : Frame W) (w : W) :=
  ∀ p, (∀ v, Reach r w v → may r p v ∧ fixed r p v) → p w

theorem round_trip (r : Frame W) (w : W) (s : serial r) :
    generated r w ↔ ∃ u, Reach r w u ∧ r u w := by
  constructor
  · intro h
    -- A return to w must use at least one edge. Split off the last one.
    have loop : Relation.TransGen r w w := by
      apply h (Relation.TransGen r w)
      intro v hv
      have path := (Logic.Paths.directed Reach.rec).mp hv
      obtain ⟨y, e⟩ := s v
      exact ⟨⟨y, e, .tail' path e⟩, .inr fun _ a => .tail' path a⟩
    obtain ⟨u, path, edge⟩ := Relation.TransGen.tail'_iff.mp loop
    exact ⟨u, (Logic.Paths.directed Reach.rec).mpr path, edge⟩
  · rintro ⟨u,a,b⟩ p f
    have h := f u a
    exact (h.2.resolve_left fun t => t h.1) w b

theorem on_path (r : Frame W) (w : W) :
    (here r w → generated r w) ∧ (generated r w → everywhere r w) :=
  ⟨fun h p a => h p (a w .root).1 (a w .root).2,
    fun h p a b => h p fun v _ => ⟨a v,b v⟩⟩

theorem restricted :
    generated actual false ∧ ¬generated forward false ∧ generated circle false ∧
    generated shared false ∧ ¬generated outside x ∧ ¬generated missing x ∧
    (∀ (r : Frame W), (∀ y, r y y) → ∀ w, generated r w) := by
  refine ⟨(on_path _ _).1 reflexive.2.1,
    fun h => missed.2.1.2.2 ((on_path _ _).2 h),
    (round_trip _ _ cycle.1).mpr ⟨true,.more .root (by unfold circle; decide),by unfold circle; decide⟩,
    (round_trip _ _ shared_result.1).mpr ⟨true,.more .root (Or.inr rfl),Or.inl rfl⟩,?_,
    fun h => without.2.2.2 ((on_path _ _).2 h),
    fun r h w => (on_path _ _).1 (transfer r w h).2.1⟩
  intro h
  obtain ⟨u,a,b⟩ := (round_trip _ _ remote.1).mp h
  have k : u ≠ z := by
    cases a with
    | root => decide
    | @more i j _ t =>
      unfold outside at t
      cases i <;> simp [link] at t <;> grind
  cases u <;> simp_all [outside,link]

def lap : Place → Place
  | x => y
  | y => z
  | z => x
def around (a b : Place) := lap a = b

theorem three :
    serial around ∧ ¬(∃ v, around x v ∧ around v x) ∧ generated around x ∧
    ¬throughout around x := by
  have s : serial around := fun _ => ⟨_,rfl⟩
  refine ⟨s,?_,(round_trip _ _ s).mpr ⟨z,.more (.more (b := y) .root rfl) rfl,rfl⟩,
    (single _ _ s ⟨z,rfl⟩ (by simp [around,lap]) (fun _ _ _ a b => a.symm.trans b)).2.1⟩
  rintro ⟨v,a,b⟩
  cases v <;> simp_all [around,lap]

end Comparison

end Philosophy.Arguments.Conceivability
end
