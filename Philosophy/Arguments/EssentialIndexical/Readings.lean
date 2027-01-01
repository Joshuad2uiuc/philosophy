module

public import Philosophy.Arguments.EssentialIndexical.Reconstruction

/-!
# Perry — The essential indexical

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.EssentialIndexical

/-!
## Alternative premises

Can a cue change the preferred action without changing any probability over worlds?
-/

namespace Alternatives
open Reconstruction
open Reconstruction.Store (k₀ range)
inductive Center where | self | near | far
open Center
abbrev Mask := Bool → Bool
def prior : Mask := fun _ => true
def even : Mask := fun _ => false
def visible (k : Mask) (w : Bool) : Center → Bool
  | self | near => true
  | far => k w
def cue (k : Mask) : State Bool Center := fun w c => visible k w c = true
def works : State Bool Center := fun _ c => c = self
def state (k : Mask) := update (cue prior) (cue k)
def good (k : Mask) (w : Bool) := if visible k w self then 3 else 0
def bad (k : Mask) (w : Bool) :=
  (if visible k w near then 1 else 0) + (if visible k w far then 2 else 0)
def mass (k : Mask) (w : Bool) := good k w + bad k w
def hits (k : Mask) := good k false + good k true
def misses (k : Mask) := bad k false + bad k true

theorem support (k : Mask) :
    (∀ q, About (cue prior) q ↔ About (state k) q) ∧
    Prefer k₀ works (state k) .follow .inspect := by
  refine ⟨(unchanged _ _).mpr (fun _ _ => ⟨self,rfl,rfl⟩),
    (follow_iff range ⟨false,self,rfl,rfl⟩).mpr ?_⟩
  intro certain
  have e : near = self := certain false near ⟨rfl,rfl⟩
  contradiction

theorem balance (k : Mask) :
    (∀ w, 2 * mass k w = mass k false + mass k true) ↔ k false = k true := by
  constructor
  · intro h
    have e := h false
    cases a : k false <;> cases b : k true <;>
      simp [mass,good,bad,visible,a,b] at e ⊢
  · intro h w
    cases w <;> cases e : k true <;> simp [mass,good,bad,visible,h,e]

theorem asymmetric :
    (∀ q, About (cue prior) q ↔ About (state id) q) ∧
    mass id false = 4 ∧ mass id true = 6 :=
  ⟨(support id).1,rfl,rfl⟩

theorem weighted_switch :
    (∀ w, mass prior w = 6 ∧ mass even w = 4) ∧
    hits prior = 6 ∧ misses prior = 6 ∧ hits even = 6 ∧ misses even = 2 ∧
    (hits prior + misses prior) * k₀.follow <
      hits prior * k₀.inspect + misses prior * (k₀.inspect + k₀.missed) ∧
    ByMean k₀ (hits even) (misses even) ∧
    Prefer k₀ works (state prior) .follow .inspect ∧
    Prefer k₀ works (state even) .follow .inspect :=
  ⟨fun _ => ⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,by decide, (Reconstruction.Store.risk).2.1,
    (support prior).2,(support even).2⟩

end Alternatives

/-!
## Boundary case

Can Perry’s decision change while every possible world and every possible identity stays open?
-/

namespace Boundary
open Reconstruction
open Act Reconstruction.Store
variable {W C : Type}
def centers (e : State W C) (c : C) := ∃ w, e w c
def keep (e f : State W C) :=
  (∀ q, About e q ↔ About f q) ∧ ∀ c, centers e c ↔ centers f c

def switch (e works : State W C) (k : Costs) :=
  ∃ cue, keep e (update e cue) ∧ Prefer k works e follow inspect ∧
    Prefer k works (update e cue) inspect follow

theorem criterion (e works : State W C) (k : Costs) (win : Window k) (live : Live e) :
    switch e works k ↔
      ¬ Holds e works ∧
      (∀ w, Worlds e w → ∃ c, e w c ∧ works w c) ∧
      (∀ c, centers e c → ∃ w, e w c ∧ works w c) := by
  constructor
  · rintro ⟨cue,⟨pres,id⟩,first,last⟩
    obtain ⟨left,old,new⟩ := (reversal win live cue).mp ⟨pres,first,last⟩
    refine ⟨old,?_,?_⟩
    · intro w hw
      obtain ⟨c,h⟩ := left w hw
      exact ⟨c,h.1,new _ _ h⟩
    · intro c hc
      obtain ⟨w,h⟩ := (id c).mp hc
      exact ⟨w,h.1,new _ _ h⟩
  · rintro ⟨old,left,right⟩
    obtain ⟨pres,first,last⟩ := (reversal (works := works) win live works).mpr
      ⟨left,old,fun _ _ h => h.2⟩
    exact ⟨works,⟨pres,fun c => ⟨right c,fun ⟨w,h⟩ => ⟨w,h.1⟩⟩⟩,first,last⟩

theorem named :
    ¬ switch before mine k₀ ∧
    Prefer k₀ mine before follow inspect ∧ Prefer k₀ mine after inspect follow := by
  refine ⟨?_, shopper.2.2.2.2.2⟩
  intro h
  obtain ⟨_,_,support⟩ := (criterion _ _ _ range before_live).mp h
  obtain ⟨w,hj,ho⟩ := support .other ⟨(.john,false),rfl⟩
  exact Person.noConfusion (Eq.trans (Eq.symm (show w.1 = .john from hj)) ho)

def allOpen : State World Person := fun _ _ => True
theorem unnamed : switch allOpen mine k₀ := by
  apply (criterion _ _ _ range ⟨(.john,false),.john,True.intro⟩).mpr
  exact ⟨fun h => Person.noConfusion (h (.john,false) .other True.intro),
    fun w _ => ⟨w.1,True.intro,rfl⟩,fun c _ => ⟨(c,false),True.intro,rfl⟩⟩
def rectangular (q : W → Prop) (r : C → Prop) : State W C :=
  fun w c => q w ∧ r c

theorem separate (e : State W C) (q : W → Prop) (r : C → Prop)
    (h : keep e (update e (rectangular q r))) :
    ∀ w c, update e (rectangular q r) w c ↔ e w c := by
  intro w c
  refine ⟨fun x => x.1,?_⟩
  intro x
  obtain ⟨_,a⟩ := (unchanged ..).mp h.1 w ⟨c,x⟩
  obtain ⟨_,b⟩ := (h.2 c).mp ⟨w,x⟩
  exact ⟨x,a.2.1,b.2.2⟩

abbrev Gestures := World → Person → Nat → Bool
def mirror (f : Gestures) (n : Nat) : State World Person :=
  fun w c => ∀ i, i < n → f w c i = f w w.1 i

theorem stays (f : Gestures) (n : Nat) :
    keep allOpen (update allOpen (mirror f n)) := by
  refine ⟨(unchanged ..).mpr (fun w _ => ⟨w.1,True.intro,fun _ _ => rfl⟩), ?_⟩
  exact fun c => ⟨fun _ => ⟨(c,false),True.intro,fun _ _ => rfl⟩,
    fun ⟨w,h⟩ => ⟨w,h.1⟩⟩

theorem mirror_test (f : Gestures) (n : Nat) :
    Prefer k₀ mine (update allOpen (mirror f n)) inspect follow ↔
    ∀ w c, w.1 ≠ c → ∃ i, i < n ∧ f w c i ≠ f w w.1 i := by
  have live : Live (update allOpen (mirror f n)) :=
    ⟨(.john,false),.john,True.intro,fun _ _ => rfl⟩
  rw [inspect_iff range live]
  constructor
  · intro ok w c ne
    apply Classical.byContradiction
    intro none
    exact ne (ok w c ⟨True.intro,fun i hi => Classical.byContradiction (fun bad => none ⟨i,hi,bad⟩)⟩)
  · intro ident w c h
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,hi,no⟩ := ident w c bad
    exact no (h.2 i hi)

def gesture : Gestures := fun w c i =>
  if i = 0 then true else match c with
  | .john => w.2
  | .other => !w.2

theorem trials :
    Prefer k₀ mine (update allOpen (mirror gesture 1)) follow inspect ∧
    Prefer k₀ mine (update allOpen (mirror gesture 2)) inspect follow ∧
    (∀ n, ¬ Prefer k₀ mine (update allOpen (mirror (fun _ _ _ => true) n)) inspect follow) := by
  have l : Live (update allOpen (mirror gesture 1)) :=
    ⟨(.john,false),.john,True.intro,fun _ _ => rfl⟩
  refine ⟨(follow_iff range l).mpr ?_,(mirror_test ..).mpr ?_,?_⟩
  · intro yes
    apply Person.noConfusion (yes (.john,false) .other ⟨True.intro,?_⟩)
    intro i hi
    have : i = 0 := by omega
    subst i
    rfl
  · rintro ⟨x,b⟩ y ne
    refine ⟨1,by decide,?_⟩
    cases x <;> cases b <;> cases y <;> simp_all [gesture]
  · intro n p
    obtain ⟨_,_,bad⟩ := (mirror_test ..).mp p (.john,false) .other (fun e => nomatch e)
    exact bad rfl
end Boundary

/-!
## Related arguments

When is knowing whose cart leaks enough to make inspection a usable action?
-/

namespace Exchange
open Reconstruction

variable {W C O M : Type} (e : State W C)
def route (k : Costs) (read : W → C → O) (works : W → C → M → Prop) :=
  ∃ policy : O → M,
    Prefer k (fun w c => works w c (policy (read w c))) e .inspect .follow
theorem common (k : Costs) (window : Window k) (live : Live e)
    (read : W → C → O) (works : W → C → M → Prop) :
    route e k read works ↔ ∀ o, ∃ m, ∀ w c, e w c → read w c = o → works w c m := by
  constructor
  · rintro ⟨f,p⟩ o
    exact ⟨f o,fun w c h a => a ▸ (inspect_iff window live).mp p w c h⟩
  intro h
  refine ⟨fun o => Classical.choose (h o),(inspect_iff window live).mpr ?_⟩
  exact fun w c a => Classical.choose_spec (h (read w c)) w c a rfl

theorem public_only (f : State W C) (same : ∀ p, About e p ↔ About f p)
    (a : Live e) (b : Live f) (k : Costs) (win : Window k)
    (read : W → O) (works : W → M → Prop) :
    route e k (fun w _ => read w) (fun w _ => works w) ↔
    route f k (fun w _ => read w) (fun w _ => works w) := by
  apply exists_congr
  intro policy
  rw [inspect_iff win a,inspect_iff win b]
  exact same (fun w => works w (policy (read w)))

theorem pairs (k : Costs) (win : Window k) (a : Live e)
    (read : W → C → O) (correct : W → C → M) (defaultMove : M) :
    route e k read (fun w c m => m = correct w c) ↔
    ∀ w c v d, e w c → e v d → read w c = read v d → correct w c = correct v d := by
  classical
  rw [common e k win a]
  constructor
  · intro h w c v d x y eq
    obtain ⟨m,p⟩ := h (read v d)
    exact (p w c x eq).symm.trans (p v d y rfl)
  · intro h o
    by_cases live : ∃ w c, e w c ∧ read w c = o
    · obtain ⟨w,c,x,p⟩ := live
      exact ⟨correct w c,fun v d y q => h w c v d x y (p.trans q.symm)⟩
    exact ⟨defaultMove,fun w c x p => False.elim (live ⟨w,c,x,p⟩)⟩
open Reconstruction.Store Reconstruction.Store.Person

def opp : Person → Person
  | john => other
  | other => john
def reaches (w : World) (c : Person) (b : Bool) := if b = w.2 then c else opp c
def success (w : World) (c : Person) (b : Bool) := reaches w c b = w.1
def lamp (w : World) (c : Person) :=
  match c with
  | john => w.2
  | other => !w.2

theorem wiring (w : World) (c : Person) (h : before w c) (b : Bool) :
    success w c b ↔ b = lamp w c := by
  obtain ⟨p,x⟩ := w
  change p = john at h
  subst p
  cases x <;> cases c <;> cases b <;> simp [success,reaches,opp,lamp]
theorem command :
    (∀ w c, before w c → ∃ m, success w c m) ∧
    (∀ read : World → O, ¬route before k₀ (fun w _ => read w) success) ∧
    route before k₀ (fun _ _ => ()) (fun w _ p => making p w) := by
  refine ⟨fun w c a => ⟨_,(wiring w c a _).mpr rfl⟩,?_,
    ⟨fun _ => john,alternate.2.2⟩⟩
  intro read h
  obtain ⟨m,q⟩ := (common before _ range before_live _ _).mp h (read (john,true))
  have a : m = true := (wiring (john,true) john rfl _).mp (q (john,true) john rfl rfl)
  have b : m = false := (wiring (john,true) other rfl _).mp (q (john,true) other rfl rfl)
  cases a.symm.trans b

theorem after_live : Live after := ⟨_,_,shopper.2.1⟩
theorem after_control :
    route after k₀ (fun w _ => w.2) success ∧
    ¬route after k₀ (fun _ _ => ()) success ∧
    (∀ w c, success w c w.2 ↔ mine w c) ∧
    Prefer k₀ mine before .follow .inspect ∧ Prefer k₀ mine after .inspect .follow := by
  refine ⟨⟨id,(inspect_iff range after_live).mpr ?_⟩,?_,?_,shopper.2.2.2.2.2⟩
  · intro w c h
    simpa [success,reaches] using (show c = w.1 from h.2.symm)
  · intro h
    obtain ⟨m,q⟩ := (common after _ range after_live _ _).mp h ()
    have a : m = true := (wiring (john,true) john rfl _).mp (q (john,true) john ⟨rfl,rfl⟩ rfl)
    have b : m = false := (wiring (john,false) john rfl _).mp (q (john,false) john ⟨rfl,rfl⟩ rfl)
    cases a.symm.trans b
  · intro w c
    simp [success,reaches,mine,making,eq_comm]
def illuminated (b : Bool) := update before (fun w c => lamp w c = b)
theorem lit (b : Bool) :
    route before k₀ lamp success ∧
    route (illuminated b) k₀ (fun _ _ => ()) success ∧
    (∀ q, About before q ↔ About (illuminated b) q) ∧
    (∀ c, ∃ w, illuminated b w c) ∧
    Prefer k₀ mine (illuminated b) .follow .inspect := by
  have seen : ∀ c, ∃ w, illuminated b w c := by
    intro c
    cases c
    · exact ⟨(john,b),rfl,rfl⟩
    exact ⟨(john,!b),rfl,by simp [lamp]⟩
  have a : Live (illuminated b) := ⟨(john,b),john,rfl,rfl⟩
  refine ⟨⟨id,(inspect_iff range before_live).mpr
    (fun w c h => (wiring w c h _).mpr rfl)⟩,
    ⟨fun _ => b,(inspect_iff range a).mpr
      (fun w c h => (wiring w c h.1 _).mpr h.2.symm)⟩,?_,seen,
    (follow_iff range a).mpr ?_⟩
  · apply (unchanged _ _).mpr
    rintro ⟨p,t⟩ ⟨c,h⟩
    by_cases e : t = b
    · exact ⟨john,h,e⟩
    exact ⟨other,h,by change (!t) = b; cases t <;> cases b <;> simp_all⟩
  · intro ok
    obtain ⟨w,h⟩ := seen other
    cases (show w.1 = john from h.1).symm.trans (ok w other h)

theorem three :
    (∀ c d : Fin 3, ∃ m, m ≠ c ∧ m ≠ d) ∧
    ¬ route (fun (_ : Unit) (_ : Fin 3) => True) k₀
      (fun _ _ => ()) (fun _ c m => m ≠ c) := by
  refine ⟨by decide,?_⟩
  intro h
  obtain ⟨m,p⟩ := (common _ _ range ⟨(),0,trivial⟩ _ _).mp h ()
  exact p () m trivial rfl rfl
end Exchange

end Philosophy.Arguments.EssentialIndexical
end
