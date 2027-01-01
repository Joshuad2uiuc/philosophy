module

public import Philosophy.Arguments.Lottery.Reconstruction

/-!
# Kyburg — The lottery paradox

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Lottery

/-!
## Alternative premises

Can every ticket’s loss be accepted somewhere without breaking conjunction within any one
context?
-/

namespace Alternatives
open Reconstruction
variable {T : Type}
def privileged (i : T) : Policy T := fun p => p i
def focus (i : T) : Policy T := fun p => ∀ x, x ≠ i → p x
def pool : Policy T := fun p => ∃ i, focus i p
def common : Policy T := fun p => ∀ i, focus i p

theorem exception (i : T) : consistent (privileged i) ∧ combine (privileged i) ∧
    ∀ j, privileged i (lose j) ↔ i ≠ j :=
  ⟨fun _ h => ⟨i,h⟩,fun _ _ h k => ⟨h,k⟩,fun _ => Iff.rfl⟩

theorem context (i j : T) (other : j ≠ i) : consistent (focus i) ∧
    combine (focus i) ∧ focus i (lose i) ∧ ¬focus i (lose j) :=
  ⟨fun _ h => ⟨j,h j other⟩,fun _ _ h k x ne => ⟨h x ne,k x ne⟩,
    fun _ h => h,fun h => h j other rfl⟩

theorem rename (f : T → T) (inj : ∀ x y, f x = f y → x = y)
    (sur : ∀ y, ∃ x, f x = y) (i : T) (p : Event T) :
    focus (f i) p ↔ focus i (p ∘ f) := by
  constructor
  · exact fun h x ne => h _ (fun e => ne (inj _ _ e))
  · intro h y ne
    obtain ⟨x,rfl⟩ := sur y
    exact h x (fun e => ne (congrArg f e))

theorem pooling (a b : T) (ne : a ≠ b) :
    consistent (pool (T := T)) ∧ (∀ i : T, pool (lose i)) ∧
    ¬combine (pool (T := T)) ∧ (∀ p : Event T, common p ↔ ∀ x, p x) := by
  have another (i : T) : ∃ j, j ≠ i := by
    by_cases h : a = i
    · exact ⟨b,h ▸ ne.symm⟩
    · exact ⟨a,h⟩
  have single (i : T) : pool (lose i) := ⟨i,fun _ h => h⟩
  refine ⟨?_,single,?_,?_⟩
  · rintro p ⟨i,h⟩
    obtain ⟨j,d⟩ := another i
    exact ⟨j,h j d⟩
  · intro join
    obtain ⟨i,h⟩ := join _ _ (single a) (single b)
    by_cases e : a = i
    · subst i
      exact (h b ne.symm).2 rfl
    · exact (h a e).1 rfl
  · intro p
    refine ⟨?_,fun h _ x _ => h x⟩
    intro h x
    obtain ⟨i,d⟩ := another x
    exact h i x d.symm

end Alternatives

/-!
## Boundary case

Can I keep the prediction that A loses when the other possible winners are distinguished?
-/

namespace Boundary
open Reconstruction

inductive Ticket where | A | B | C deriving DecidableEq
open Ticket
def draw := [A,B,C]
def weight (a b c : Nat) : Ticket → Nat | A => a | B => b | C => c
def coarse (a b c : Nat) (x : Bool) := if x then b+c else a
def sole (t : Ticket) : Event Ticket := fun x => x = t
variable (a b c : Nat)

theorem focal :
    stable (coarse a b c) [false,true] (lose false) ↔ a < b + c := by
  rw [stability_iff (by decide)]
  simp [mass,neg,lose,coarse]

theorem retain :
    stable (weight a b c) draw (lose A) ↔ a < b ∧ a < c := by
  rw [stability_iff (by decide)]
  simp [mass,neg,lose,weight,draw]

theorem alternatives :
    (stable (weight a b c) draw (sole B) ↔ a+c < b) ∧
    (stable (weight a b c) draw (sole C) ↔ a+b < c) ∧
    (stable (weight a b c) draw yes ↔ 0 < a ∧ 0 < b ∧ 0 < c) := by
  simp only [stability_iff (xs := draw) (by decide)]
  simp [mass,neg,sole,weight,draw,yes]

def licensed (p : Event Ticket) : Prop :=
  ∃ H, stable (weight a b c) draw H ∧ (∃ x ∈ draw, H x) ∧ covers draw H p

theorem support_options (H : Event Ticket) (live : ∃ x ∈ draw, H x)
    (loss : covers draw H (lose A)) :
    H = lose A ∨ H = sole B ∨ H = sole C := by
  have noA : ¬ H A := fun h => loss A (by decide) h rfl
  have other : H B ∨ H C := by
    obtain ⟨x,_,h⟩ := live
    cases x
    · exact (noA h).elim
    · exact .inl h
    · exact .inr h
  by_cases hb : H B
  · by_cases hc : H C
    · left; funext x; cases x <;> simp [lose,noA,hb,hc]
    · right; left; funext x; cases x <;> simp [sole,noA,hb,hc]
  · have hc := other.resolve_left hb
    right; right; funext x; cases x <;> simp [sole,noA,hb,hc]

theorem prediction :
    licensed a b c (lose A) ↔ (a < b ∧ a < c) ∨ a+c < b ∨ a+b < c := by
  obtain ⟨left,right,_⟩ := alternatives a b c
  constructor
  · rintro ⟨H,s,l,h⟩
    rcases support_options H l h with rfl | rfl | rfl
    · exact .inl ((retain _ _ _).mp s)
    · exact .inr (.inl (left.mp s))
    · exact .inr (.inr (right.mp s))
  · rintro (both | hb | hc)
    · exact ⟨_,(retain a b c).mpr both,⟨B,by decide,by simp [lose]⟩,fun _ _ h => h⟩
    · exact ⟨_,left.mpr hb,⟨B,by decide,rfl⟩,by rintro _ _ rfl; simp [lose]⟩
    · exact ⟨_,right.mpr hc,⟨C,by decide,rfl⟩,by rintro _ _ rfl; simp [lose]⟩

def joint : Event Ticket := fun x => lose A x ∧ lose B x

theorem joint_test : licensed a b c joint ↔ a+b < c := by
  have rc := (alternatives a b c).2.1
  constructor
  · rintro ⟨H,s,l,h⟩
    have noB : ¬ H B := fun m => (h B (by decide) m).2 rfl
    rcases support_options H l (fun x mem y => (h x mem y).1) with rfl | rfl | rfl
    · exact (noB (by simp [lose])).elim
    · exact (noB rfl).elim
    · exact rc.mp s
  · intro h
    exact ⟨_,rc.mpr h,⟨C,by decide,rfl⟩,by rintro _ _ rfl; simp [joint,lose]⟩

theorem three_draws :
    (stable (coarse 1 1 1) [false,true] (lose false) ∧ ¬ licensed 1 1 1 (lose A)) ∧
    (stable (weight 1 2 2) draw (lose A) ∧ ¬ licensed 1 2 2 joint) ∧
    (stable (coarse 1 1 3) [false,true] (lose false) ∧
      ¬ stable (weight 1 1 3) draw (lose A) ∧
      licensed 1 1 3 (lose A) ∧ licensed 1 1 3 joint) := by
  simp only [focal,prediction,retain,joint_test]
  decide

theorem selection :
    let P := accepts (weight 1 1 3) draw 2
    let Q := accepts (weight 1 1 3) draw 0
    combine P ∧ safeOn draw P ∧ P joint ∧ ¬ P (lose C) ∧
    combine Q ∧ safeOn draw Q ∧ ¬ Q (lose A) ∧ ¬ Q (lose B) := by
  intro P Q
  have nd : draw.Nodup := by decide
  have pt : stable (weight 1 1 3) draw (sole C) :=
    (alternatives _ _ _).2.1.mpr (by decide)
  have qt : stable (weight 1 1 3) draw yes :=
    (alternatives _ _ _).2.2.mpr (by decide)
  have ep : P = covers draw (sole C) := by
    have m : mass (weight 1 1 3) draw (neg (sole C)) = 2 := by
      simp [mass,weight,draw,neg,sole]
    simpa only [m] using stable_repair nd pt
  have eq : Q = covers draw yes := by
    have m : mass (weight 1 1 3) draw (neg yes) = 0 := by
      simp [mass,draw,neg,yes]
    simpa only [m] using stable_repair nd qt
  rw [ep,eq]
  refine ⟨fun _ _ p q i e h => ⟨p i e h,q i e h⟩,
    fun _ p => ⟨C,by decide,p C (by decide) rfl⟩, ?_, fun p => p C (by decide) rfl rfl,
    fun _ _ p q i e h => ⟨p i e h,q i e h⟩,
    fun _ p => ⟨A,by decide,p A (by decide) trivial⟩,fun p => p A (by decide) trivial rfl,
    fun p => p B (by decide) trivial rfl⟩
  rintro _ _ rfl
  simp [joint,lose]
end Boundary

/-!
## Related arguments

When more winners are distinguished, can a lost prediction return without new evidence?
-/

namespace Exchange
open Reconstruction

variable {T : Type} {xs : List T} {w : T → Nat} {q f : T → Nat} {H K p : Event T}

def Visible (q : T → Nat) (p : Event T) := ∀ a b, q a = q b → (p a ↔ p b)
def Finer (f q : T → Nat) := ∀ a b, f a = f b → q a = q b
def sub (xs : List T) (H K : Event T) := ∀ a ∈ xs, H a → K a

structure Admits (w : T → Nat) (xs : List T) (q : T → Nat) (H : Event T) : Prop where
  visible : Visible q H
  live : ∃ a ∈ xs, H a
  stable : ∀ E, Visible q E → (∃ x ∈ xs, H x ∧ E x) →
    mass w xs (fun y => E y ∧ ¬H y) < mass w xs (fun y => E y ∧ H y)

def Selects (w : T → Nat) (xs : List T) (q : T → Nat) (H : Event T) :=
  Admits w xs q H ∧ ∀ K, Admits w xs q K → sub xs H K

def Allowed (w : T → Nat) (xs : List T) (q : T → Nat) (p : Event T) :=
  Visible q p ∧ ∃ H, Admits w xs q H ∧ sub xs H p

theorem nested (h : Admits w xs q H) (k : Admits w xs q K) :
    sub xs H K ∨ sub xs K H := by
  by_cases e : ∃ x ∈ xs, H x ∧ ¬K x
  · right
    intro y hy ky
    apply Classical.byContradiction; intro nh
    let d := fun a => (H a ∧ ¬ K a) ∨ (K a ∧ ¬ H a)
    have v : Visible q d := by
      intro a b eq
      simp only [d,h.visible a b eq,k.visible a b eq]
    obtain ⟨x,hx,h1,h2⟩ := e
    have m := h.stable d v ⟨x,hx,h1,Or.inl ⟨h1,h2⟩⟩
    have n := k.stable d v ⟨y,hy,ky,Or.inr ⟨ky,nh⟩⟩
    have u : mass w xs (fun a => d a ∧ H a) ≤ mass w xs (fun a => d a ∧ ¬ K a) :=
      mass_mono fun _ _ t => ⟨t.1,(t.1.resolve_right (fun z => z.2 t.2)).2⟩
    have z : mass w xs (fun a => d a ∧ K a) ≤ mass w xs (fun a => d a ∧ ¬ H a) :=
      mass_mono fun _ _ t => ⟨t.1,(t.1.resolve_left (fun z => z.2 t.2)).2⟩
    omega
  exact .inl fun a ha x => Classical.byContradiction fun n => e ⟨a,ha,x,n⟩

theorem whole (nd : xs.Nodup) (pos : ∀ i ∈ xs, 0 < w i) (live : ∃ i, i ∈ xs)
    (q : T → Nat) : Admits w xs q yes := by
  obtain ⟨i,m⟩ := live
  have s : stable w xs yes := by
    rw [stability_iff nd]
    rw [mass_zero (p := neg yes) (fun _ _ a => a trivial)]
    exact fun x h _ => pos x h
  exact ⟨fun _ _ _ => Iff.rfl,⟨i,m,trivial⟩,fun e _ => s e⟩

theorem least (ex : ∃ G, Admits w xs q G) :
    ∃ G, Selects w xs q G := by
  have choose (ys : List T) : ∃ G, Admits w xs q G ∧
      ∀ a ∈ ys, a ∈ xs → G a → ∀ K, Admits w xs q K → K a := by
    induction ys with
    | nil =>
      obtain ⟨g,h⟩ := ex
      exact ⟨g,h,by simp⟩
    | cons a as ih =>
      obtain ⟨g,h,p⟩ := ih
      by_cases step : ∀ (_ : a ∈ xs), g a → ∀ K, Admits w xs q K → K a
      · refine ⟨g,h,?_⟩
        intro x m
        rcases List.mem_cons.mp m with rfl|u
        · exact step
        exact p _ u
      have better : ∃ k, Admits w xs q k ∧ sub xs k g ∧ ¬k a := by
        apply Classical.byContradiction
        intro n
        apply step
        intro m t k hk
        rcases nested h hk with u|u
        · exact u _ m t
        exact Classical.byContradiction fun no => n ⟨k,hk,u,no⟩
      obtain ⟨k,hk,u,no⟩ := better
      refine ⟨k,hk,?_⟩
      intro x m z tx
      rcases List.mem_cons.mp m with rfl|i
      · exact (no tx).elim
      exact p _ i z (u _ z tx)
  obtain ⟨g,h,t⟩ := choose xs
  exact ⟨g,h,fun k hk a m ha => t a m m ha k hk⟩

theorem strongest (a : Selects w xs q H) :
    Allowed w xs q p ↔ Visible q p ∧ sub xs H p := by
  constructor
  · rintro ⟨v,k,h,s⟩
    exact ⟨v,fun x m g => s x m (a.2 _ h x m g)⟩
  exact fun ⟨v,h⟩ => ⟨v,H,a.1,h⟩

def hull (xs : List T) (q : T → Nat) (H : Event T) : Event T :=
  fun a => ∃ x ∈ xs, H x ∧ q x = q a

theorem project (ref : Finer f q) (live : Admits w xs f H) :
    Admits w xs q (hull xs q H) := by
  have contain : sub xs H (hull xs q H) := fun x m h => ⟨x,m,h,rfl⟩
  obtain ⟨a,m,t⟩ := live.live
  refine ⟨fun a b e => by simp only [hull,e],⟨a,m,contain _ m t⟩,?_⟩
  rintro E v ⟨y,_,⟨x,mx,hx,xy⟩,ey⟩
  have z := live.stable E (fun i j h => v i j (ref i j h))
    ⟨x,mx,hx,(v _ _ xy).mpr ey⟩
  apply Nat.lt_of_le_of_lt _ (Nat.lt_of_lt_of_le z _)
  · exact mass_mono fun a ma h => ⟨h.1,fun pa => h.2 (contain a ma pa)⟩
  exact mass_mono fun a ma h => ⟨h.1,contain a ma h.2⟩

theorem no_return (ref : Finer f q) (v : Visible q p) :
    Allowed w xs f p → Allowed w xs q p := by
  rintro ⟨_,k,h,s⟩
  refine ⟨v,_,project ref h,?_⟩
  rintro x _ ⟨y,m,t,e⟩
  exact (v _ _ e).mp (s y m t)

theorem drop (ref : Finer f q) (v : Visible q p) (a : Selects w xs q H)
    (b : Selects w xs f K) (lost : ¬sub xs H p) : ¬sub xs K p := by
  intro kept
  have k := (strongest (p := p) b).mpr ⟨fun x y e => v _ _ (ref x y e),kept⟩
  exact lost (((strongest a).mp (no_return ref v k)).2)

theorem cell (v : Visible q H) (n : ∃ x ∈ xs, H x) :
    Admits w xs q H ↔
    ∀ a ∈ xs, H a → mass w xs (neg H) < mass w xs (fun y => q a = q y) := by
  constructor
  · intro h a m ha
    let E : Event T := fun x => q a = q x ∨ ¬H x
    have vis : Visible q E := fun x y e => by simp only [E,e,v x y e]
    have z := h.stable E vis ⟨a,m,ha,.inl rfl⟩
    apply Nat.lt_of_le_of_lt _ (Nat.lt_of_lt_of_le z _)
    · exact mass_mono fun _ _ notH => ⟨.inr notH,notH⟩
    exact mass_mono fun _ _ d => d.1.resolve_right (fun h => h d.2)
  intro h
  refine ⟨v,n,?_⟩
  rintro e k ⟨x,m,hx,ex⟩
  apply Nat.lt_of_le_of_lt _ (Nat.lt_of_lt_of_le (h x m hx) _)
  · exact mass_mono fun _ _ z => z.2
  exact mass_mono fun y _ z => ⟨(k _ _ z).mp ex,(v _ _ z).mp hx⟩

theorem coarsen_inside (h : Admits w xs f H) (v : Visible q H)
    (coarse : ∀ a ∈ xs, H a → ∀ y ∈ xs, f a = f y → q a = q y) :
    Admits w xs q H := by
  apply (cell v h.live).mpr
  intro a m k
  exact Nat.lt_of_lt_of_le ((cell h.visible h.live).mp h a m k)
    (mass_mono (coarse a m k))

def pooled (w : T → Nat) (xs : List T) (p : Event T) := ∃ q, Allowed w xs q p
open Classical in
noncomputable def ask (p : Event T) (i : T) := if p i then 1 else 0

theorem focal (x y : T) : ask p x = ask p y ↔ (p x ↔ p y) := by
  by_cases a : p x <;> by_cases b : p y <;> simp [ask,a,b]

theorem majority :
    pooled w xs p ↔ mass w xs (neg p) < mass w xs p := by
  constructor
  · rintro ⟨_,_,H,h,s⟩
    obtain ⟨i,m,k⟩ := h.live
    have c := (cell h.visible h.live).mp h i m k
    apply Nat.lt_of_le_of_lt _ (Nat.lt_of_lt_of_le c _)
    · exact mass_mono fun x mx n d => n (s _ mx d)
    exact mass_mono fun y my e => s _ my ((h.visible _ _ e).mp k)
  intro e
  have n : ∃ i ∈ xs, p i := by
    apply Classical.byContradiction
    intro no
    rw [mass_zero (p := p) (fun i m h => no ⟨i,m,h⟩)] at e
    omega
  have v : Visible (ask p) p := fun _ _ => (focal ..).mp
  refine ⟨ask p,v,p,(cell v n).mpr ?_,fun _ _ => id⟩
  intro i _ h
  exact Nat.lt_of_lt_of_le e (mass_mono fun j _ k => (focal ..).mpr
    ⟨fun _ => k,fun _ => h⟩)

theorem single_question :
    combine (Allowed w xs q) ∧ consistent (Allowed w xs q) := by
  constructor
  · rintro a b ⟨u,H,h,e⟩ ⟨v,K,k,d⟩
    refine ⟨fun x y t => and_congr (u _ _ t) (v _ _ t),?_⟩
    rcases nested h k with s|s
    · exact ⟨H,h,fun x m z => ⟨e _ m z,d _ m (s _ m z)⟩⟩
    exact ⟨K,k,fun x m z => ⟨e _ m (s _ m z),d _ m z⟩⟩
  rintro p ⟨_,_,h,s⟩
  obtain ⟨x,m,k⟩ := h.live
  exact ⟨x,s x m k⟩

theorem jointly_impossible (live : ∃ i, i ∈ xs)
    (tiny : ∀ i ∈ xs, mass w xs (neg (lose i)) < mass w xs (lose i)) :
    (∀ i ∈ xs, pooled w xs (lose i)) ∧ ¬ combine (pooled w xs) := by
  have each : ∀ i ∈ xs, pooled w xs (lose i) := fun i m => majority.mpr (tiny i m)
  refine ⟨each,?_⟩
  have c : consistent (pooled w xs) := fun a ⟨_,k⟩ => single_question.2 a k
  have d : closed xs (pooled w xs) := by
    intro p r h s
    exact majority.mpr (Nat.lt_of_le_of_lt (mass_mono fun i m n x => n (s i m x))
      (Nat.lt_of_lt_of_le (majority.mp h) (mass_mono s)))
  obtain ⟨i,m⟩ := live
  exact kyburg (A := pooled w xs) (fun _ _ h s => d _ _ h (fun x _ => s x)) c
    (fun a y => y = a) xs (fun y => y ∈ xs)
    (d _ _ (each _ m) (fun _ g _ => g)) (fun a g => ⟨a,g,rfl⟩) each

theorem fine (sep : ∀ x y, q x = q y → x = y) (live : ∃ x ∈ xs, H x) :
    Admits w xs q H ↔ stable w xs H := by
  have every (p : Event T) : Visible q p := fun x y h => by rw [sep _ _ h]
  exact ⟨fun a e => a.stable e (every e),fun h => ⟨every H,live,fun e _ => h e⟩⟩

theorem tie (sep : ∀ x y, q x = q y → x = y) (nd : xs.Nodup) (i : T) (m : i ∈ xs) :
    ¬Allowed (fun _ => 1) xs q (lose i) := by
  rintro ⟨_,H,h,s⟩
  obtain ⟨x,hx,t⟩ := h.live
  have a := (stability_iff nd H).mp ((fine sep h.live).mp h) x hx t
  have b : 1 ≤ mass (fun _ => 1) xs (neg H) := by
    refine Nat.le_trans (Nat.le_of_eq (mass_point (w := fun _ => 1) nd m).symm) ?_
    apply mass_mono
    rintro _ _ rfl k
    exact s _ m k rfl
  exact Nat.not_lt_of_ge b a

def draw : List Nat := [0,1,2,3,4,5,6]
def fair (_ : Nat) := 1
def pairs (i : Nat) := (i+1)/2
def middle (i : Nat) := min 2 (pairs i)
def coarse (i : Nat) := min 1 (pairs i)

theorem movement :
    Finer (@id Nat) pairs ∧ Finer pairs middle ∧ Finer middle coarse ∧
    Visible coarse (lose 0) := by
  unfold Finer Visible middle coarse pairs lose
  constructor
  · intro x y e; rw [show x = y from e]
  refine ⟨fun _ _ e => congrArg _ e,?_,?_⟩ <;> intro a b e <;> omega

theorem paired : Admits fair draw pairs (lose 0) := by
  have v : Visible pairs (lose 0) := by
    intro a b e
    exact movement.2.2.2 _ _ (movement.2.2.1 _ _ (movement.2.1 _ _ e))
  apply (cell v ⟨1,by decide,by unfold lose; decide⟩).mpr
  intro a m h
  simp [draw] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [mass,draw,pairs,neg,lose,fair] at h ⊢

theorem voluntary :
    Admits fair draw coarse (lose 0) ∧ Admits fair draw middle (lose 0) ∧
    Admits fair draw middle yes ∧ ¬ sub draw yes (lose 0) ∧
    Admits fair draw pairs (lose 0) ∧ ¬ Allowed fair draw id (lose 0) := by
  have v : Visible middle (lose 0) :=
    fun _ _ e => movement.2.2.2 _ _ (movement.2.2.1 _ _ e)
  have g := coarsen_inside paired v (fun _ _ _ y _ e => movement.2.1 _ y e)
  exact ⟨coarsen_inside g movement.2.2.2 (fun _ _ _ y _ e => movement.2.2.1 _ y e),g,
    whole (by decide) (fun _ _ => by simp [fair]) ⟨0,by decide⟩ _,
    fun h => h 0 (by decide) trivial rfl,paired,
    tie (fun _ _ h => h) (by decide) _ (by decide)⟩

theorem split (w : T → Nat) (xs : List T) (p : Event T) :
    mass w xs p + mass w xs (neg p) = mass w xs yes := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    by_cases h : p x <;> simp [mass,neg,h,yes] at ih ⊢ <;> omega

theorem million (nd : xs.Nodup) (size : xs.length = 1000000) :
    (∀ i ∈ xs, pooled (fun _ => 1) xs (lose i)) ∧
    ¬ combine (pooled (fun _ => 1) xs) := by
  apply jointly_impossible
  · cases xs with
    | nil => contradiction
    | cons x t => exact ⟨x,by simp⟩
  intro i m
  have a := split (fun _ => 1) xs (lose i)
  rw [uniform_mass,size] at a
  have b : mass (fun _ => 1) xs (neg (lose i)) = 1 :=
    (mass_eq (q := fun y => y = i) (by simp [neg,lose])).trans (mass_point nd m)
  omega

def tip (i : Nat) := if i = 6 then 7 else 1
def last (i : Nat) := i = 6

theorem changed_odds :
    Admits tip draw id last ∧ Allowed tip draw id (lose 0) ∧
    Allowed tip draw id (lose 5) ∧
    Allowed tip draw id (fun x => lose 0 x ∧ lose 5 x) := by
  have a : Admits tip draw id last := by
    apply (fine (xs := draw) (H := last) (q := @id Nat) (fun _ _ h => h) ⟨6,by decide,rfl⟩).mpr
    apply (stability_iff (by decide : draw.Nodup) last).mpr
    rintro i _ (rfl : i = 6)
    simp [mass,draw,last,neg,tip]
  have g (i : Nat) (h : i ≠ 6) : Allowed tip draw id (lose i) := by
    refine ⟨fun x y e => by rw [show x = y from e],last,a,?_⟩
    intro j _ k eq
    exact h (eq.symm.trans k)
  exact ⟨a,g 0 (by decide),g 5 (by decide),single_question.1 _ _ (g 0 (by decide)) (g 5 (by decide))⟩

theorem mixed :
    Admits tip draw pairs (hull draw pairs last) ∧
    hull draw pairs last 5 ∧ ¬ last 5 ∧
    ¬ Visible pairs (lose 5) ∧ ¬ Allowed tip draw pairs (lose 5) ∧
    Allowed tip draw id (lose 5) := by
  have v : ¬Visible pairs (lose 5) :=
    fun h => ((h 6 5 rfl).mp (show 6 ≠ (5 : Nat) by decide)) rfl
  exact ⟨project movement.1 changed_odds.1,⟨6,by decide,rfl,rfl⟩,by unfold last; decide,
    v,fun h => v h.1,changed_odds.2.2.1⟩

def cautious (xs : List T) (q : T → Nat) (p : Event T) :=
  Visible q p ∧ ∃ H, Admits (fun _ => 1) xs q H ∧ strict xs 99 100 H ∧ sub xs H p

theorem cautious_within : combine (cautious xs q) := by
  rintro a b ⟨u,H,h,m,e⟩ ⟨v,K,k,n,d⟩
  refine ⟨fun x y t => and_congr (u _ _ t) (v _ _ t),?_⟩
  rcases nested h k with s|s
  · exact ⟨H,h,m,fun x i z => ⟨e _ i z,d _ i (s _ i z)⟩⟩
  exact ⟨K,k,n,fun x i z => ⟨e _ i (s _ i z),d _ i z⟩⟩

theorem cautious_pool :
    (∃ q, cautious xs q p) ↔ strict xs 99 100 p := by
  constructor
  · rintro ⟨_,_,H,_,h,s⟩
    unfold strict at *
    have c : mass (fun _ => 1) xs (neg p) ≤ mass (fun _ => 1) xs (neg H) :=
      mass_mono fun i m n h => n (s i m h)
    omega
  intro h
  have m := split (fun _ => 1) xs p
  rw [uniform_mass] at m
  have high : mass (fun _ => 1) xs (neg p) < mass (fun _ => 1) xs p := by
    unfold strict at h
    omega
  have n : ∃ i ∈ xs, p i := by
    apply Classical.byContradiction
    intro no
    rw [mass_zero (p := p) (fun i m h => no ⟨i,m,h⟩)] at high
    omega
  have v : Visible (ask p) p := fun _ _ => (focal ..).mp
  refine ⟨ask p,v,p,(cell v n).mpr ?_,h,fun _ _ => id⟩
  intro i _ a
  exact Nat.lt_of_lt_of_le high (mass_mono fun j _ k => (focal ..).mpr
    ⟨fun _ => k,fun _ => a⟩)

theorem cautious_million (ts : List Nat) (nd : ts.Nodup) (size : ts.length = 1000000) :
    (∀ i ∈ ts, ∃ q, cautious ts q (lose i)) ∧
    ¬ combine (fun p => ∃ q, cautious ts q p) := by
  have eq : (fun p => ∃ q, cautious ts q p) = strict ts 99 100 :=
    funext fun _ => propext cautious_pool
  exact ⟨fun i m => cautious_pool.mpr ((million_tickets nd size).1 i m),
    fun h => (million_tickets nd size).2 (eq ▸ h)⟩

end Exchange

end Philosophy.Arguments.Lottery
end
