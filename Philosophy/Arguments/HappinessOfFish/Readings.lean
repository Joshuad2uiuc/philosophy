module

public import Philosophy.Arguments.HappinessOfFish.Reconstruction

/-!
# Zhuangzi and Huizi — The happiness of fish

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.HappinessOfFish

/-!
## Alternative premises

Can Huizi know Zhuangzi’s ignorance in turbulent water if calm swimming reliably indicates joy?
-/

namespace Alternatives
open Reconstruction
def exception : Scene := ⟨true,true,false⟩
def reliable (w : Scene) := w.easy = true → w.calm = true → hidden w

variable {D : Scene → Prop}
def h (u : Subtype D) := hView u.val
def z (u : Subtype D) := zView u.val
def joy (u : Subtype D) := hidden u.val
def sign (u : Subtype D) := publicJoy u.val

theorem exactly_one (w : Scene) : reliable w ↔ w ≠ exception := by
  rcases w with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp [exception,reliable,hidden]

theorem calm (s : D still) :
    K z sign (⟨still,s⟩ : Subtype D) ∧
      (K z joy (⟨still,s⟩ : Subtype D) ↔ ¬ D exception) := by
  refine ⟨fun v e => (signal_test still).mpr ⟨rfl,rfl⟩ v.val e,?_,?_⟩
  · exact fun know ex => Bool.noConfusion (know ⟨exception,ex⟩ rfl)
  · intro no v e
    have ok : reliable v.val := (exactly_one v.val).mpr (fun eq => no (eq ▸ v.property))
    exact ok (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem turbulent (a : D swift) (b : D struggling) :
    joy (⟨swift,a⟩ : Subtype D) ∧ ignorant z joy (⟨swift,a⟩ : Subtype D) :=
  ⟨rfl,fun k => Bool.noConfusion (k ⟨struggling,b⟩ rfl)⟩

theorem observer (s : D still) (a : D swift) (b : D struggling) :
    K h (ignorant z joy) (⟨swift,a⟩ : Subtype D) ↔ D exception := by
  constructor
  · intro k
    exact Classical.byContradiction fun no =>
      k ⟨still,s⟩ rfl ((calm s).2.mpr no)
  · intro ex
    rw [knows_ignorance_iff]
    intro v e
    change v.val.easy = true at e
    cases c : v.val.calm
    · exact ⟨⟨struggling,b⟩,Prod.ext e.symm c.symm, Bool.noConfusion⟩
    · exact ⟨⟨exception,ex⟩,Prod.ext e.symm c.symm,Bool.noConfusion⟩

theorem reversal :
    ¬ K h (ignorant z joy) (⟨swift, by simp [reliable,swift]⟩ : Subtype reliable) ∧
    K h (ignorant z joy) (⟨swift,trivial⟩ : Subtype (fun _ => True : Scene → Prop)) := by
  constructor
  · intro k
    have x := (observer (D := reliable) (by simp [reliable,still,hidden]) (by simp [reliable,swift])
      (by simp [reliable,struggling])).mp k
    exact Bool.noConfusion (x rfl rfl)
  · exact (observer trivial trivial trivial).mpr trivial
end Alternatives

/-!
## Boundary case

Can both questions on the bridge grant knowledge while keeping their parallel form?
-/

namespace Boundary
open Reconstruction
variable {W H Z : Type} (h : W → H) (z : W → Z) (p : W → Prop)

def grants (b q : W → Prop) := (∃ v, b v) ∧ ∀ v, b v → q v

def fits {S : Type} (view : W → S) (b : W → Prop) (w : W) :=
  ∀ v, b v → view v = view w

theorem fallible_iff (w : W) :
    (∃ b, fits h b w ∧ grants b (K z p)) ↔ ¬ K h (ignorant z p) w := by
  rw [rejoinder_iff]
  constructor
  · rintro ⟨b,ok,⟨v,bv⟩,all⟩
    exact ⟨v,ok v bv,all v bv⟩
  · rintro ⟨v,eq,k⟩
    exact ⟨(· = v),fun x e => e.symm ▸ eq,⟨v,rfl⟩,fun x e => e.symm ▸ k⟩

theorem uniform_cost (w : W) :
    ¬ (K z p w ∧ K h (ignorant z p) w) :=
  fun pair => factive h _ _ pair.2 pair.1

theorem shared_cost (a b : W → Prop)
    (ask : grants a (K z p)) (reply : grants b (K h (ignorant z p))) :
    ¬ ∃ v, a v ∧ b v := by
  rintro ⟨v,ha,hb⟩
  exact uniform_cost h z p v ⟨ask.2 _ ha,reply.2 _ hb⟩

theorem stable_cost (a : W → Prop) (asked : grants a (K z p)) :
    ¬ grants a (ignorant z p) := by
  obtain ⟨v,hv⟩ := asked.1
  exact fun denial => denial.2 v hv (asked.2 v hv)

theorem both_source (w : W) (q r : W → Prop) (asked : q w) (replied : r w) :
    ¬ (sourceRule q z p w ∧ sourceRule r h (ignorant z p) w) :=
  fun pair => uniform_cost h z p w ⟨pair.1 asked,pair.2 replied⟩

inductive Water where | placid | rush | foam | distress
open Water

/- Z sees the current. H sees a patch of foam that occurs only in
swift water. A joyful rush need not show foam. -/
def flow : Water → Bool
  | placid => false
  | _ => true

def glint : Water → Bool
  | foam => true
  | _ => false

def joy : Water → Prop
  | distress => False
  | _ => True

theorem clear : K flow joy placid := by
  intro v hv
  cases v <;> first | trivial | cases hv

theorem barrier : K glint (ignorant flow joy) foam := by
  apply (knows_ignorance_iff ..).mpr
  intro v hv
  refine ⟨distress,?_,id⟩
  cases v <;> first | rfl | cases hv

def dual (w : W) :=
  ∃ a b, fits h a w ∧ grants a (K z p) ∧
    fits z b w ∧ grants b (K h (ignorant z p))

def gap (w : W) :=
  ∃ v u, h v = h w ∧ z u = z w ∧ ¬ ∃ t, z t = z v ∧ h t = h u

theorem shape (w : W) : (∃ q, dual h z q w) ↔ gap h z w := by
  constructor
  · rintro ⟨q,a,b,ha,⟨⟨v,hv⟩,first⟩,zb,⟨u,hu⟩,second⟩
    refine ⟨v,u,ha v hv,zb u hu,?_⟩
    rintro ⟨t,zt,ht⟩
    exact second u hu t ht (fun j e => first v hv j (e.trans zt))
  · rintro ⟨v,u,hv,zu,miss⟩
    refine ⟨(fun x => z x = z v),(· = v),(· = u),?_,⟨⟨v,rfl⟩,?_⟩,?_,⟨u,rfl⟩,?_⟩
    · rintro _ rfl
      exact hv
    · rintro _ rfl t e
      exact e
    · rintro _ rfl
      exact zu
    · rintro _ rfl t ht knows
      exact miss ⟨t,knows t rfl,ht⟩

theorem nested_cost (w : W) (nest : refinesAt z h w ∨ refinesAt h z w) :
    ¬ dual h z p w := by
  intro pair
  obtain ⟨v,u,hv,zu,miss⟩ := (shape h z w).mp ⟨p,pair⟩
  rcases nest with f|f
  · exact miss ⟨v,rfl,hv.trans (f u zu).symm⟩
  · exact miss ⟨u,zu.trans (f v hv).symm,rfl⟩

theorem crossing :
    joy rush ∧ ignorant flow joy rush ∧
    ¬ K glint (ignorant flow joy) rush ∧
    ∃ a b, fits glint a rush ∧ grants a (K flow joy) ∧
      fits flow b rush ∧ grants b (K glint (ignorant flow joy)) ∧ grants b joy := by
  refine ⟨True.intro,fun k => k distress rfl,fun h => h placid rfl clear,
    (· = placid),(· = foam),?_,⟨⟨placid,rfl⟩,?_⟩,?_,⟨⟨foam,rfl⟩,?_⟩,⟨foam,rfl⟩,?_⟩
  · rintro _ rfl
    rfl
  · rintro _ rfl
    exact clear
  · rintro _ rfl
    rfl
  · rintro _ rfl
    exact barrier
  · rintro _ rfl
    trivial

theorem rectangle :
    let a : Bool × Bool := (false,false)
    let l := @Prod.fst Bool Bool
    let r := @Prod.snd Bool Bool
    ¬ refinesAt l r a ∧ ¬ refinesAt r l a ∧ ¬ ∃ q, dual l r q a := by
  refine ⟨fun f => Bool.noConfusion (f (false,true) rfl),
    fun f => Bool.noConfusion (f (true,false) rfl),?_⟩
  intro pair
  obtain ⟨v,u,_,_,miss⟩ := (shape _ _ _).mp pair
  exact miss ⟨(u.1,v.2),rfl,rfl⟩

theorem site_contrast :
    ¬ K (withSite glint (fun _ => ())) (ignorant flow joy) rush ∧
    K (withSite glint flow) (ignorant flow joy) rush := by
  refine ⟨fun h => h placid rfl clear,?_⟩
  intro v hv k
  exact k distress (congrArg Prod.snd hv).symm

theorem nested_archive (w : Scene) (q : Scene → Prop) :
    ¬ dual hView zView q w :=
  nested_cost hView zView q w (Or.inl (fun _ e => congrArg Prod.fst e))

theorem split_content :
    K hView (K zView askedHere) still ∧
    K zView (K hView (ignorant zView hidden)) still ∧
    ¬ K hView (K zView hidden) still ∧ hidden still := by
  refine ⟨?_,?_,fun k => specific_without_total.2.1 still rfl (k still rfl),rfl⟩
  · intro v hv u hu
    exact (congrArg Prod.fst hu).trans hv
  · intro v _ u hu
    exact (hidden_unsettled v u hu).1

theorem joy_probe :
    dual glint flow joy rush ∧ gap glint flow rush ∧
    ¬ dual glint flow (fun _ => True) rush := by
  obtain ⟨_,_,_,a,b,f,g,r,s,_⟩ := crossing
  have ok : dual glint flow joy rush := ⟨a,b,f,g,r,s⟩
  refine ⟨ok,(shape glint flow rush).mp ⟨joy,ok⟩,?_⟩
  rintro ⟨_,_,_,_,_,⟨v,bv⟩,reply⟩
  exact reply v bv v rfl (fun _ _ => True.intro)

/- No guarantee from mere utterance. Even in a world with true joy,
a question raised exactly when foam appears can coexist with a warranted denial. -/
def voiced (w : Water) := glint w = true

theorem challenge :
    joy foam ∧ K glint voiced foam ∧
    K glint (ignorant flow joy) foam ∧
    ¬ K glint (sourceRule voiced flow joy) foam :=
  ⟨True.intro,fun _ e => e,barrier,
    fun h => barrier foam rfl (h foam rfl rfl)⟩

/- An alternate gloss on the second question asks whether Huizi knows
which of the two answers is correct. -/
def decides (w : W) := K h (K z p) w ∨ K h (ignorant z p) w

theorem whether_iff (w : W) :
    K z p w ∧ decides h z p w ↔ K h (K z p) w := by
  constructor
  · rintro ⟨k,a|b⟩
    · exact a
    · exact (uniform_cost h z p w ⟨k,b⟩).elim
  · exact fun k => ⟨factive h _ w k,Or.inl k⟩

theorem whether_witness :
    K zView askedHere still ∧ decides hView zView askedHere still :=
  (whether_iff _ _ _ _).mpr split_content.1

end Boundary

/-!
## Related arguments

What must the resemblance between Huizi and Zhuangzi, and Zhuangzi and the fish, preserve to
let Huizi know that Zhuangzi fails to know their joy?
-/

namespace Exchange
open Reconstruction

variable {W H Z F : Type} (h : W → H) (z : W → Z) (f : W → F) (p : W → Prop)

-- Bijection between the possible views held by Zhuangzi and
-- the possible internal states of the fish. Respect the actual state.
def Mirror (w : W) (m : Z → F) :=
  m (z w) = f w ∧
  (∀ x y, h x = h w → h y = h w → m (z x) = m (z y) → z x = z y) ∧
  (∀ x, h x = h w → ∃ y, z y = z w ∧ f y = m (z x)) ∧
  (∀ y, z y = z w → ∃ x, h x = h w ∧ m (z x) = f y)

theorem exact_parallel (w : W) {m : Z → F} (a : Mirror h z f w m) :
    readsAll h z w ↔ readsAll z f w := by
  rw [reads_all_iff,reads_all_iff]
  constructor
  · intro d y hy
    obtain ⟨x,hx,e⟩ := a.2.2.2 y hy
    rw [← e,d x hx,a.1]
  · intro d x hx
    obtain ⟨y,hy,e⟩ := a.2.2.1 x hx
    apply a.2.1 x w hx rfl
    rw [← e,d y hy,a.1]

-- Does at least one missed distinction cross the joy boundary?
def Exception (w : W) (m : Z → F) :=
  ∃ x, h x = h w ∧ z x ≠ z w ∧ ∃ y, f y = m (z x) ∧ ¬ p y
def tracks := ∀ a b, f a = f b → (p a ↔ p b)

theorem specific (w : W) {m : Z → F} (a : Mirror h z f w m) (joy : p w)
    (stable : tracks f p) : ignorant z p w ↔ Exception h z f p w m := by
  rw [open_possibility]
  constructor
  · rintro ⟨y,hy,no⟩
    obtain ⟨x,hx,e⟩ := a.2.2.2 y hy
    refine ⟨x,hx,?_,y,e.symm,no⟩
    intro eq
    rw [eq,a.1] at e
    exact no ((stable w y e).mp joy)
  · rintro ⟨x,hx,_,y,hy,no⟩
    obtain ⟨u,zu,fu⟩ := a.2.2.1 x hx
    exact ⟨u,zu,fun yes => no ((stable u y (fu.trans hy.symm)).mp yes)⟩

theorem across (w : W) (m : W → Z → F)
    (a : ∀ v, h v = h w → Mirror h z f v (m v)) (stable : tracks f p) :
    K h (ignorant z p) w ↔ ∀ v, h v = h w → p v → Exception h z f p v (m v) := by
  constructor
  · intro k v hv j
    exact (specific h z f p v (a v hv) j stable).mp (k v hv)
  · intro each
    apply (knows_ignorance_iff h z p w).mpr
    intro v hv
    by_cases j : p v
    · exact (open_possibility z p v).mp
        ((specific h z f p v (a v hv) j stable).mpr (each v hv j))
    · exact ⟨v,rfl,j⟩

def cannotSettle (w : W) := ¬ K h (K z p) w ∧ ¬ K h (ignorant z p) w

theorem two_sided (w : W) : cannotSettle h z p w ↔
    (∃ x, h x = h w ∧ ignorant z p x) ∧ ∃ y, h y = h w ∧ K z p y := by
  unfold cannotSettle
  exact and_congr (open_possibility h (K z p) w) (rejoinder_iff h z p w)

theorem strong_concession (w : W) (a : cannotSettle h z p w) :
    ¬ readsAll h z w ∧ ¬ entitled h (ignorant z p) w ∧ ¬ K h (K z p) w :=
  ⟨fun d => (d p).elim a.1 a.2,a.2,a.1⟩

-- The display indicates pleasure or hunger, depending on the current.
-- Both observers see it. Zhuangzi can also distinguish the current.
structure Pond where
  calm : Bool
  pleased : Bool
  hungry : Bool

abbrev Law := Bool → Bool
def showCue (r : Law) (s : Pond) := if r s.calm then s.pleased else s.hungry
def see (r : Law) (s : Pond) := (s.calm,showCue r s)
def fish (s : Pond) := (s.pleased,s.hungry)
def joy (s : Pond) := s.pleased = true
def other (r : Law) (s : Pond) := if r s.calm then s.hungry else s.pleased
def scene (r : Law) (c a b : Bool) : Pond :=
  if r c then ⟨c,a,b⟩ else ⟨c,b,a⟩
def link (r : Law) (s : Pond) (v : Bool × Bool) :=
  fish (scene r s.calm v.2 ((v.1 ^^ s.calm) ^^ other r s))

theorem parts (r : Law) (c a b : Bool) : see r (scene r c a b) = (c,a) ∧
    other r (scene r c a b) = b := by
  cases e : r c <;> simp [scene,e,see,showCue,other]

theorem rebuild (r : Law) (s : Pond) :
    scene r s.calm (showCue r s) (other r s) = s := by
  cases e : r s.calm <;> simp [showCue,other,scene,e]

theorem scale (r : Law) (c a b d : Bool)
    (e : fish (scene r c a b) = fish (scene r c a d)) : b = d := by
  cases u : r c <;> simp [fish,scene,u] at e <;> exact e

theorem matching (r : Law) (s : Pond) :
    Mirror (showCue r) (see r) fish s (link r s) := by
  have xor1 : ∀ a b : Bool, ((a ^^ a) ^^ b) = b := by decide
  have xor2 : ∀ a b c d : Bool, ((a ^^ c) ^^ d) = ((b ^^ c) ^^ d) → a = b := by decide
  have xor3 : ∀ a b c : Bool, ((((a ^^ b) ^^ c) ^^ b) ^^ c) = a := by decide
  refine ⟨?_,?_,?_,?_⟩
  · change fish (scene r s.calm (showCue r s) ((s.calm ^^ s.calm) ^^ other r s)) = _
    rw [xor1,rebuild]
  · intro x y a b e
    simp only [link,see,a,b] at e
    exact Prod.ext (xor2 _ _ _ _ (scale _ _ _ _ _ e)) (a.trans b.symm)
  · intro x a
    refine ⟨scene r s.calm (showCue r x) ((x.calm ^^ s.calm) ^^ other r s),?_,rfl⟩
    rw [(parts _ _ _ _).1,a]
    rfl
  · intro y a
    let row := (other r y ^^ s.calm) ^^ other r s
    let x := scene r row (showCue r s) false
    have v : see r x = (row,showCue r s) := (parts _ _ _ _).1
    refine ⟨x,congrArg Prod.snd v,?_⟩
    rw [v]
    change fish (scene r s.calm (showCue r s) ((row ^^ s.calm) ^^ other r s)) = _
    unfold row
    rw [xor3,← (show y.calm = s.calm from congrArg Prod.fst a),
        ← (show showCue r y = showCue r s from congrArg Prod.snd a),rebuild]

theorem full_gap (r : Law) (s : Pond) :
    ¬ readsAll (showCue r) (see r) s ∧ ¬ readsAll (see r) fish s := by
  have v := (parts r (!s.calm) (showCue r s) false).1
  have no : ¬ readsAll (showCue r) (see r) s := by
    intro all
    have eq := (reads_all_iff _ _ _).mp all _ (congrArg Prod.snd v)
    have bad : (!s.calm) = s.calm := congrArg Prod.fst (v.symm.trans eq)
    cases e : s.calm <;> simp [e] at bad
  exact ⟨no,fun a => no ((exact_parallel _ _ _ _ (matching r s)).mpr a)⟩

theorem reliable (r : Law) (s : Pond) :
    K (see r) joy s ↔ r s.calm = true ∧ joy s := by
  constructor
  · intro k
    refine ⟨?_,factive _ _ _ k⟩
    have b := k (scene r s.calm (showCue r s) false) (parts _ _ _ _).1
    cases d : r s.calm
    · simp [scene,joy,d] at b
    · rfl
  · rintro ⟨law,a⟩ v e
    have c : v.calm = s.calm := congrArg Prod.fst e
    have u : showCue r v = showCue r s := congrArg Prod.snd e
    simp [showCue,c,law] at u
    exact u.trans a

theorem concern (r : Law) (s : Pond) :
    K (showCue r) (ignorant (see r) joy) s ↔
    (showCue r s = false ∨ ∀ c, r c = false) := by
  constructor
  · intro k
    cases e : showCue r s
    · exact .inl rfl
    · right
      intro c
      let v := scene r c true true
      have b : showCue r v = showCue r s := (congrArg Prod.snd (parts r c true true).1).trans e.symm
      cases d : r c
      · rfl
      · exact (k v b ((reliable r v).mpr (by simp [v,scene,d,joy]))).elim
  · intro h v hv k
    obtain ⟨a,b⟩ := (reliable r v).mp k
    rcases h with c|c
    · unfold joy at b
      rw [c] at hv
      simp [showCue,a,b] at hv
    · exact Bool.noConfusion (a.symm.trans (c _))

def eddy : Pond := ⟨false,true,true⟩
def smooth : Pond := ⟨true,true,true⟩

theorem rival_scenes :
    joy eddy ∧ joy smooth ∧ ¬ joy ⟨false,false,true⟩ ∧
    showCue id eddy = showCue id smooth ∧
    K (see id) joy smooth ∧ ignorant (see id) joy eddy ∧
    cannotSettle (showCue id) (see id) joy eddy ∧
    cannotSettle (showCue id) (see id) joy smooth := by
  have no : ignorant (see id) joy eddy :=
    fun k => Bool.noConfusion ((reliable _ _).mp k).1
  have yes := (reliable id smooth).mpr ⟨rfl,rfl⟩
  exact ⟨rfl,rfl,by unfold joy; decide,rfl,yes,no,
    (two_sided _ _ _ _).mpr ⟨⟨eddy,rfl,no⟩,smooth,rfl,yes⟩,
    (two_sided _ _ _ _).mpr ⟨⟨eddy,rfl,no⟩,smooth,rfl,yes⟩⟩

theorem local_contrast :
    Exception (showCue id) (see id) fish joy eddy (link id eddy) ∧
    ¬ Exception (showCue id) (see id) fish joy smooth (link id smooth) ∧
    ¬ K (showCue id) (ignorant (see id) joy) eddy := by
  have t : tracks fish joy := fun a b e => by unfold joy; rw [show a.pleased = b.pleased from congrArg Prod.fst e]
  have h := rival_scenes.2.2.2.2
  exact ⟨(specific _ _ _ joy _ (matching id eddy) rfl t).mp h.2.1,
    fun a => (specific _ _ _ joy _ (matching id smooth) rfl t).mpr a h.1,
    h.2.2.1.2⟩

theorem fixed_display :
    K (showCue (fun _ => true)) (K (see (fun _ => true)) joy) eddy ∧
    K (showCue (fun _ => false)) (ignorant (see (fun _ => false)) joy) eddy ∧
    showCue (fun _ => true) eddy = showCue (fun _ => false) eddy ∧
    see (fun _ => true) eddy = see (fun _ => false) eddy ∧
    joy eddy := by
  exact ⟨fun v h => (reliable _ _).mpr ⟨rfl,h⟩,
    (concern _ _).mpr (.inr (fun _ => rfl)),rfl,rfl,rfl⟩

-- Huizi may know the particular failure without any bijection.
def overlook (_ : Pond) := ()
def weak := see (fun _ => false)

theorem counter_cost : joy eddy ∧ ¬ readsAll overlook weak eddy ∧
    K overlook (ignorant weak joy) eddy ∧
    ¬ ∃ m, Mirror overlook weak fish eddy m := by
  have a : weak eddy ≠ weak smooth := by unfold weak see; decide
  have b : weak eddy ≠ weak ⟨false,true,false⟩ := by unfold weak see; decide
  have c : weak smooth ≠ weak ⟨false,true,false⟩ := by unfold weak see; decide
  refine ⟨rfl,fun r => a (((reads_all_iff _ _ _).mp r smooth rfl).symm),
    fun v _ k => Bool.noConfusion ((reliable (fun _ => false) _).mp k).1,?_⟩
  rintro ⟨m,mir⟩
  have snd (s : Pond) : (m (weak s)).2 = true := by
    obtain ⟨y,hy,v⟩ := mir.2.2.1 s rfl
    rw [← v]
    exact congrArg Prod.snd hy
  have apart (s t : Pond) (ne : weak s ≠ weak t) :
      (m (weak s)).1 ≠ (m (weak t)).1 := by
    intro e
    exact ne (mir.2.1 s t rfl rfl (Prod.ext e ((snd s).trans (snd t).symm)))
  have three : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact three _ _ _ (apart _ _ a) (apart _ _ b) (apart _ _ c)

-- Return to the shared display. A rule for recognizing ease from it can
-- leave felt happiness unresolved.
def ease (r : Law) (s : Pond) := showCue r s = true

theorem shared_recognition (r : Law) (s : Pond) (e : ease r s) :
    K (showCue r) (K (see r) (ease r)) s ∧
    (K (showCue r) (K (see r) joy) s ↔ ∀ c, r c = true) := by
  refine ⟨fun _ a _ b => (congrArg Prod.snd b).trans (a.trans e),?_⟩
  constructor
  · intro k c
    have a := (parts r c true false).1
    have yes := k _ ((congrArg Prod.snd a).trans e.symm)
    have out := ((reliable r _).mp yes).1
    rwa [show (scene r c true false).calm = c from congrArg Prod.fst a] at out
  · intro every v a u b
    have eq : showCue r u = true := (congrArg Prod.snd b).trans (a.trans e)
    simp [showCue,every] at eq
    exact eq

theorem bridge : K (showCue id) (K (see id) (ease id)) eddy ∧
    ¬ K (showCue id) (K (see id) joy) eddy ∧
    ¬ K (showCue id) (sourceRule (ease id) (see id) joy) eddy := by
  have h := shared_recognition id eddy rfl
  have no : ¬ K (showCue id) (K (see id) joy) eddy :=
    fun k => Bool.noConfusion (h.2.mp k false)
  have heard : K (showCue id) (ease id) eddy := fun _ a => a
  exact ⟨h.1,no,fun k => no ((request_iff _ _ _ _ _ heard).mp k)⟩

-- Every distinction between live fish states concerns joy.
-- This can be weaker than identifying every state outside the current range.
def decisive (w : W) := ∀ y, z y = z w → f y ≠ f w → p w → ¬ p y

theorem narrow (w : W) {m : Z → F} (a : Mirror h z f w m)
    (cost : decisive z f p w) (concede : ¬ readsAll h z w) : ignorant z p w := by
  intro know
  apply concede
  apply (exact_parallel _ _ _ _ a).mpr
  apply (reads_all_iff _ _ _).mpr
  intro y hy
  exact Classical.byContradiction fun e => cost y hy e (factive _ _ _ know) (know _ hy)

theorem warrant (w : W) (m : W → Z → F)
    (a : ∀ v, h v = h w → Mirror h z f v (m v))
    (cost : ∀ v, h v = h w → decisive z f p v)
    (concede : ¬ readsAll h z w) : entitled h (ignorant z p) w := by
  intro v hv
  apply narrow h z f p v (a v hv) (cost v hv)
  intro read
  apply concede
  apply (reads_all_iff _ _ _).mpr
  have e := (reads_all_iff _ _ _).mp read
  exact fun y hy => (e y (hy.trans hv.symm)).trans (e w hv.symm).symm

theorem hunger_only (s : Pond) : decisive weak fish joy s := by
  intro y same ne a b
  have e : y.hungry = s.hungry := congrArg Prod.snd same
  exact ne (Prod.ext (b.trans a.symm) e)

theorem confirmed : ¬ readsAll (showCue (fun _ => false)) weak eddy ∧
    entitled (showCue (fun _ => false)) (ignorant weak joy) eddy := by
  have no := (full_gap (fun _ => false) eddy).1
  exact ⟨no,warrant _ _ _ _ _ (link (fun _ => false))
    (fun _ _ => matching _ _) (fun _ _ => hunger_only _) no⟩

-- Can Huizi supply one correspondence across every possibility he admits?
def CommonMap (w : W) (m : Z → F) := ∀ v, h v = h w → Mirror h z f v m

theorem backfire (w : W) {m : Z → F} (same : CommonMap h z f w m)
    (access : refinesAt z h w) : readsAll h z w ∧ readsAll z f w := by
  have all : readsAll z f w := by
    apply (reads_all_iff _ _ _).mpr
    intro v hv
    rw [← (same v (access v hv)).1,hv,(same w rfl).1]
  exact ⟨(exact_parallel h z f w (same w rfl)).mpr all,all⟩

theorem recovered (w : W) {m : Z → F} (same : CommonMap h z f w m)
    (access : refinesAt z h w) (stable : tracks f p) (yes : p w) : K z p w := by
  have e := (reads_all_iff _ _ _).mp (backfire _ _ _ _ same access).2
  exact fun v hv => (stable v w (e v hv)).mpr yes

theorem cannot_name (r : Law) (s : Pond) :
    ¬ ∃ m, CommonMap (showCue r) (see r) fish s m := by
  rintro ⟨m,d⟩
  have access : refinesAt (see r) (showCue r) s := fun _ e => congrArg Prod.snd e
  exact (full_gap r s).1 (backfire _ _ _ _ d access).1

abbrev Square := Bool × Bool
def parity (v : Square) := v.1 ^^ v.2
def bright (v : Square) := parity v = true
def chart (w : Square) (x : Bool) := w.1 ^^ x

theorem one_chart (w : Square) :
    CommonMap Prod.fst Prod.snd parity w (chart w) := by
  intro v e
  have cancel : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b = c := by decide
  have solve : ∀ a b c : Bool, (((a ^^ b) ^^ c) ^^ c) = (a ^^ b) := by decide
  have solve2 : ∀ a b : Bool, (a ^^ (a ^^ b)) = b := by decide
  refine ⟨?_,fun _ _ _ _ d => cancel _ _ _ d,?_,?_⟩
  · unfold chart parity; rw [e]
  · intro x _
    exact ⟨((w.1 ^^ x.2) ^^ v.2,v.2),rfl,solve _ _ _⟩
  · intro y _
    exact ⟨(v.1,w.1 ^^ parity y),rfl,solve2 _ _⟩

theorem crossing (w : Square) : ¬ refinesAt Prod.snd Prod.fst w ∧
    ¬ readsAll Prod.fst Prod.snd w ∧
    K Prod.fst (unsettled Prod.snd bright) w ∧
    CommonMap Prod.fst Prod.snd parity w (chart w) := by
  have ne : ∀ b : Bool, (!b) ≠ b := by decide
  have d : ∀ b : Bool, (b ^^ b) ≠ true := by decide
  have u : ∀ b : Bool, ((!b) ^^ b) = true := by decide
  refine ⟨fun r => ne _ (r (!w.1,w.2) rfl),
    fun all => ne _ (((reads_all_iff _ _ _).mp all) (w.1,!w.2) rfl),?_,one_chart w⟩
  apply (knows_unsettled_iff _ _ _ _).mpr
  exact fun v _ => ⟨⟨(v.2,v.2),rfl,d _⟩,⟨(!v.2,v.2),rfl,u _⟩⟩

theorem row_constant (w : Square) : ¬ ∃ m, CommonMap Prod.fst Prod.snd Prod.fst w m := by
  rintro ⟨m,d⟩
  have a := (d w rfl).1
  have b := (d (w.1,!w.2) rfl).1
  have eq : (!w.2) = w.2 :=
    (d w rfl).2.1 (w.1,!w.2) w rfl rfl (b.trans a.symm)
  exact (show ∀ x : Bool, (!x) ≠ x by decide) _ eq

theorem all_shared (w : Square) :
    CommonMap Prod.fst Prod.fst Prod.fst w id ∧
    refinesAt Prod.fst Prod.fst w := by
  refine ⟨?_,fun _ e => e⟩
  intro v _
  exact ⟨rfl,fun _ _ _ _ e => e,fun x e => ⟨x,e,rfl⟩,fun y e => ⟨y,e,rfl⟩⟩

end Exchange

end Philosophy.Arguments.HappinessOfFish
end
