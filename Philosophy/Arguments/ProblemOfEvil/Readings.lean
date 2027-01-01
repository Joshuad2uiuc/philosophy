module

public import Philosophy.Arguments.ProblemOfEvil.Reconstruction

/-!
# Mackie and Walton — The logical problem of evil

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.ProblemOfEvil

/-!
## Alternative premises

Does avoiding each harm have to introduce an equally severe harm when goods stay fixed?
-/

namespace Alternatives
open Reconstruction.Choice
variable {A E : Type}

-- Equal goods. Every feasible way of avoiding this harm must introduce
-- a new harm of at least equal severity. No one-to-one matching is required.
def ranked (c : Problem A E) (s : E → Nat) : Prop :=
  ∀ p, c.feasible p → ∀ e, c.harmful e → c.occurs c.selected e → ¬ c.occurs p e →
    ∃ f, c.harmful f ∧ c.occurs p f ∧ ¬ c.occurs c.selected f ∧ s e ≤ s f

theorem efficient_of_ranked (c : Problem A E) (s : E → Nat) (ok : ranked c s) :
    efficient c := by
  intro p hp sub e he occ
  apply Classical.byContradiction
  intro avoid
  obtain ⟨f, hf, introF, absent, _⟩ := ok p hp e he occ avoid
  exact absent (sub f hf introF)

theorem uniform (c : Problem A E) (n : Nat) :
    ranked c (fun _ => n) ↔ efficient c := by
  refine ⟨efficient_of_ranked c _, ?_⟩
  intro good p hp e he occ avoid
  apply Classical.byContradiction
  intro nonew
  apply avoid
  apply good p hp _ e he occ
  intro f hf introF
  exact Classical.byContradiction fun absent =>
    nonew ⟨f, hf, introF, absent, Nat.le_refl _⟩

theorem threshold (s : Bool → Nat) :
    ranked tradeoff s ↔ s false ≤ s true := by
  constructor
  · intro h
    obtain ⟨f, _, here, _, le⟩ :=
      h (some true) trivial false trivial rfl (fun e => Bool.noConfusion e)
    change f = true at here
    exact here ▸ le
  · intro le p _ e _ occ avoid
    change e = false at occ
    subst e
    cases p with
    | none => exact False.elim (avoid trivial)
    | some b =>
      cases b with
      | false => exact False.elim (avoid rfl)
      | true => exact ⟨true, trivial, rfl, fun h => Bool.noConfusion h, le⟩

def severity (n : Nat) (e : Bool) : Nat := if e then n else 5

theorem contrast :
    efficient tradeoff ∧ ¬ ranked tradeoff (severity 3) ∧
    ranked tradeoff (severity 5) ∧ ranked tradeoff (severity 6) :=
  ⟨tradeoff_good, fun h => (by decide : ¬(5 ≤ 3)) ((threshold _).mp h),
   (threshold _).mpr (by decide), (threshold _).mpr (by decide)⟩

-- A choice of lesser and greater harms, a shared harm, or two new harms.
-- The selected plan incurs none (severity 5), some false costs 3.
def score (n : Nat) : Option Bool → Nat
  | none => 5
  | some b => if b then n else 3

def alternatives (shared : Bool) : Problem (Option Bool) (Option Bool) where
  feasible := fun _ => True
  selected := none
  allowed := trivial
  harmful := fun _ => True
  occurs := fun p e => e = p ∨ (shared = true ∧ e = some true)

theorem cheaper_switch (shared : Bool) :
    ¬ ranked (alternatives shared) (score 6) := by
  intro ok
  obtain ⟨f, _, occ, absent, le⟩ :=
    ok (some false) trivial none trivial (.inl rfl)
      (by simp [alternatives])
  rcases occ with h | h
  · subst f
    exact (by decide : ¬(5 ≤ 3)) le
  · exact absent (.inr h)

def split : Problem Bool (Option Bool) where
  feasible := fun _ => True
  selected := false
  allowed := trivial
  harmful := fun _ => True
  occurs := fun p e => e.isSome = p

def total (s : Option Bool → Nat) (p : Bool) : Nat :=
  if p then s (some true) + s (some false) else s none

theorem aggregation :
    (∀ p, split.feasible p → total (score 3) split.selected ≤ total (score 3) p) ∧
    ¬ ranked split (score 3) := by
  constructor
  · intro p _
    cases p <;> decide
  · intro ok
    obtain ⟨f, _, occ, _, le⟩ :=
      ok true trivial none trivial rfl (fun h => Bool.noConfusion h)
    cases f with
    | none => exact Bool.noConfusion occ
    | some b =>
      cases b <;> exact (by decide : ¬(5 ≤ 3)) le

def reverseSplit : Problem Bool (Option Bool) := {split with selected := true, allowed := trivial}

theorem reused_witness :
    ranked reverseSplit (score 3) ∧
    ∃ p, reverseSplit.feasible p ∧ total (score 3) p < total (score 3) reverseSplit.selected := by
  refine ⟨?_, false, trivial, by decide⟩
  intro p _ e _ occ avoid
  cases p with
  | true => exact False.elim (avoid occ)
  | false =>
    refine ⟨none, trivial, rfl, fun h => Bool.noConfusion h, ?_⟩
    cases e with
    | none => exact Bool.noConfusion occ
    | some b => cases b <;> decide

-- Assume a single independently greater good. Its availability is supplied
-- as plan data and does not depend on the ranked test's verdict.
def lossException (c : Problem A E) (s : E → Nat) (benefit : A → Prop) : Prop :=
  ∀ p, c.feasible p → ∀ e, c.harmful e → c.occurs c.selected e → ¬ c.occurs p e →
    (benefit c.selected ∧ ¬ benefit p) ∨
    ∃ f, c.harmful f ∧ c.occurs p f ∧ ¬ c.occurs c.selected f ∧ s e ≤ s f

theorem fixed_goods (c : Problem A E) (s : E → Nat) :
    lossException c s (fun _ => True) ↔ ranked c s := by
  simp [lossException, ranked]

theorem loss_boundary (benefit : Option Bool → Prop) :
    lossException tradeoff (severity 3) benefit ↔
      benefit (some false) ∧ ¬ benefit (some true) := by
  constructor
  · intro ok
    rcases ok (some true) trivial false trivial rfl (fun h => Bool.noConfusion h)
      with h | ⟨f, _, here, _, le⟩
    · exact h
    · change f = true at here
      subst f
      exact False.elim ((by decide : ¬(5 ≤ 3)) le)
  · intro loss p _ e _ occ avoid
    change e = false at occ
    subst e
    cases p with
    | none => exact False.elim (avoid trivial)
    | some b =>
      cases b with
      | false => exact False.elim (avoid rfl)
      | true => exact Or.inl loss

end Alternatives

/-!
## Boundary case

Can a creator prevent a single wrong merely because the person could freely choose well?
-/

namespace Boundary
open Reconstruction Reconstruction.Walton

/- True means no offense. A response profile is given, never chosen. -/
structure Menu (A : Type) where
  allowed : A → Prop
  possible : A → Bool → Prop
  response : A → Bool
  consistent : ∀ a, possible a (response a)
  chosen : A
  live : allowed chosen

variable {A : Type} (m : Menu A)
def chance := ∃ a, m.allowed a ∧ m.possible a true
def indirect := ∃ a, m.allowed a ∧ m.response a = true
def secure := ∃ a, m.allowed a ∧ ∀ r, m.possible a r → r = true

theorem order : (secure m → indirect m) ∧ (indirect m → chance m) := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,h _ (m.consistent a)⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,h ▸ m.consistent a⟩

inductive OptionAt where | current | alternative | disabled
open OptionAt

def test (admitBlock good : Bool) : Menu OptionAt where
  allowed a := a ≠ disabled ∨ admitBlock = true
  possible a r := a ≠ disabled ∨ r = true
  response a := match a with
    | current => false
    | alternative => good
    | disabled => true
  consistent a := by
    cases a
    · exact Or.inl (fun h => by cases h)
    · exact Or.inl (fun h => by cases h)
    · exact Or.inr rfl
  chosen := current
  live := Or.inl (fun h => by cases h)

theorem split (good : Bool) :
    chance (test false good) ∧ ¬ secure (test false good) := by
  refine ⟨⟨current,Or.inl (fun h => by cases h),Or.inl (fun h => by cases h)⟩,?_⟩
  rintro ⟨a,ha,h⟩
  have openAct : a ≠ disabled := ha.elim id (fun f => by cases f)
  exact Bool.noConfusion (h false (Or.inl openAct))

theorem profiles (good : Bool) :
    (test false good).possible = (test false false).possible ∧
    (test false good).allowed = (test false false).allowed ∧
    (indirect (test false good) ↔ good = true) := by
  refine ⟨rfl,rfl,?_,fun h => ⟨alternative,Or.inl (fun h => by cases h),h⟩⟩
  rintro ⟨a,ha,h⟩
  cases a with
  | current => cases h
  | alternative => exact h
  | disabled => exact ha.elim (fun f => (f rfl).elim) (fun f => by cases f)

theorem scope (good : Bool) : secure (test true good) := by
  refine ⟨disabled,Or.inr rfl,?_⟩
  exact fun _ h => h.elim (fun f => (f rfl).elim) id

/- The actor is false, the sole target is true. Capacity on irrelevant
pairs is granted to keep Walton's unrestricted (8) in view. -/
def translate (ability : Prop) : Interpretation Bool where
  inhabited := ⟨false⟩
  G x := x = false
  O x := x = false
  B y := y = true ∧ m.response m.chosen = false
  C x y := x = false → y = true → ability
  P x y := x = false ∧ y = true ∧ m.response m.chosen = true

theorem active (ability : Prop) (bad : m.response m.chosen = false) :
    let w := translate m ability
    p10 w ∧ p12 w ∧ p14 w ∧ (p08 w ↔ ability) ∧ (p07 w ↔ ¬ ability) := by
  refine ⟨⟨false,rfl,rfl⟩,?_,⟨true,rfl,bad⟩,⟨fun h => h false rfl true rfl rfl,
    fun cap _ _ _ _ _ => cap⟩,?_,?_⟩
  · rintro ⟨x,h⟩ _
    exact Bool.noConfusion (bad.symm.trans (h true ⟨rfl,bad⟩).2.2)
  · intro h cap
    have p := h false rfl true ⟨rfl,bad⟩ (fun _ _ => cap)
    exact Bool.noConfusion (bad.symm.trans p.2.2)
  · exact fun h _ gx _ by' c => (h (c gx by'.1)).elim

theorem mixed :
    let t := test false false
    p07 (translate t (indirect t)) ∧ p08 (translate t (chance t)) ∧
    p10 (translate t (chance t)) ∧ p12 (translate t (chance t)) ∧
    ¬ p09 (translate t (chance t)) ∧ ¬ p13 (translate t (chance t)) := by
  let t := test false false
  obtain ⟨h10,h12,h14,h8,_⟩ := active t (chance t) rfl
  have miss : ¬ indirect t := fun h => Bool.noConfusion ((profiles false).2.2.mp h)
  exact ⟨(active t (indirect t) rfl).2.2.2.2.mpr miss,
    h8.mpr (split false).1,h10,h12,
    fun h => Bool.noConfusion (h false rfl rfl true ⟨rfl,rfl⟩).2.2,fun no => no h14⟩

theorem return_to_power (good : Bool) :
    let t := test false good
    let w := translate t (indirect t)
    (p08 w ↔ good = true) ∧ (p07 w ↔ ¬ good = true) ∧
    p10 w ∧ p12 w ∧ p14 w := by
  obtain ⟨h10,h12,h14,h8,h7⟩ := active (test false good) (indirect (test false good)) rfl
  have r := (profiles good).2.2
  exact ⟨h8.trans r,h7.trans (not_congr r),h10,h12,h14⟩

/- Re-select the other free option. A favorable response yields an
actual prevention in the stipulated single-offense interpretation. -/
def switch : Menu OptionAt :=
  { test false true with chosen := alternative, live := Or.inl (fun h => by cases h) }

theorem success :
    let w := translate switch (indirect switch)
    p07 w ∧ p08 w ∧ p10 w ∧ p12 w ∧ p09 w ∧ p13 w ∧ w.P false true ∧
    ¬ secure switch := by
  let w := translate switch (indirect switch)
  have empty : p13 w := by
    rintro ⟨_,_,bad⟩
    cases bad
  have rule : p07 w := fun _ _ y bad _ => (empty ⟨y,bad⟩).elim
  have power : p08 w := fun _ _ _ _ _ => ⟨alternative,switch.live,rfl⟩
  exact ⟨rule,power,⟨false,rfl,rfl⟩,fun _ => empty,step09 w rule power,
    empty,⟨rfl,rfl,rfl⟩,(split true).2⟩

theorem block_restores_power :
    let t := test true false
    let w := translate t (indirect t)
    p08 w ∧ ¬ p07 w := by
  have can := (order _).1 (scope false)
  obtain ⟨_,_,_,power,rule⟩ := active (test true false) (indirect (test true false)) rfl
  exact ⟨power.mpr can,fun h => rule.mp h can⟩

end Boundary

/-!
## Related arguments

What must prevention mean for Walton to infer that no evil occurs, and can that same sense
govern the demand on a good agent?
-/

namespace Exchange

open Reconstruction Reconstruction.Walton Reconstruction.Occurrence

/- The faster fielder is false. The potential window break is true. -/
structure Play where
  aimed : Prop
  tries : Prop
  skill : Prop
  reserve : Prop

variable (p : Play)
def breaks (catching standby : Prop) := p.aimed ∧ ¬catching ∧ ¬standby
def caught := p.aimed ∧ p.tries ∧ p.skill
def damage := breaks p (caught p) p.reserve

def candidate (credit : Prop) : Interpretation Bool :=
  { safe with P := fun x y => x = false ∧ y = true ∧ credit }
def happens (y : Bool) := y = true ∧ damage p
def present (credit : Prop) := actual (candidate credit) (happens p)

theorem interface_rule (credit : Prop) :
    (p07 (candidate credit) ↔ credit) ∧
    (p07 (present p credit) ↔ (damage p → credit)) ∧
    (success (candidate credit) (happens p) ↔ (credit → ¬ damage p)) ∧
    (p12 (present p credit) ↔ (credit → ¬ damage p)) ∧
    (p14 (present p credit) ↔ damage p) ∧
    p08 (present p credit) ∧ p10 (present p credit) := by
  refine ⟨⟨fun h => (h false rfl true rfl rfl).2.2,
      fun _h _ gx _ by' _ => ⟨gx,by',_h⟩⟩,
    ⟨fun h d => (h false rfl true ⟨rfl,rfl,d⟩ rfl).2.2,
      fun h _ gx _ by' _ => ⟨gx,by'.1,h by'.2.2⟩⟩,
    ⟨fun h c d => h false true ⟨rfl,rfl,c⟩ ⟨rfl,d⟩,
      fun h _ _ q e => h q.2.2 e.2⟩,
    ⟨fun h c d => h ⟨false, fun _ b => ⟨rfl,b.1,c⟩⟩ ⟨true,rfl,rfl,d⟩,
      fun h => derived_bridge _ _ (fun _ _ q e => h q.2.2 e.2)⟩,
    ⟨fun h => h.elim (fun _ b => b.2.2), fun d => ⟨true,rfl,rfl,d⟩⟩,
    fun _ o _ => o, ⟨false,rfl,rfl⟩⟩

def miss : Play := ⟨True,True,False,False⟩
theorem failed_attempt :
    let m := present miss miss.tries
    p07 m ∧ p08 m ∧ p10 m ∧ p14 m ∧ ¬p12 m ∧ ¬p13 m := by
  obtain ⟨_,h,_,_,e,a,b⟩ := interface_rule miss miss.tries
  have d := e.mpr ⟨trivial,fun c => c.2.2,id⟩
  have rule := h.mpr (fun _ => trivial)
  exact ⟨rule,a,b,d,fun j => contradiction _ rule a b j d, fun n => n d⟩

def clear : Play := ⟨True,True,True,False⟩
def idle : Play := ⟨False,False,True,False⟩
def covered : Play := ⟨True,True,True,True⟩
def plain := ¬ damage p
def depends := plain p ∧ breaks p False p.reserve

theorem first_change :
    plain idle ∧ ¬depends idle ∧ depends clear ∧
    plain covered ∧ caught covered ∧ ¬depends covered := by
  simp [plain,depends,damage,breaks,caught,idle,clear,covered]

/- Admit removing the reserve under a context judgment. Other
circumstances are unchanged. A catch must actually have occurred. -/
def credit (allow : Prop) :=
  caught p ∧ ∃ remove : Prop, (remove → allow) ∧
    breaks p False (p.reserve ∧ ¬ remove)

theorem admissible (allow : Prop) :
    credit p allow ↔ caught p ∧ (¬ p.reserve ∨ allow) := by
  constructor
  · rintro ⟨h,r,hr,_,_,n⟩
    by_cases b : p.reserve
    · exact ⟨h,Or.inr (hr (Classical.byContradiction fun no => n ⟨b,no⟩))⟩
    · exact ⟨h,Or.inl b⟩
  · rintro ⟨h,c⟩
    exact ⟨h,allow,id,h.1,id,fun b => c.elim (fun n => n b.1) b.2⟩

theorem alternatives :
    (credit p False ↔ depends p) ∧ (credit p True ↔ caught p) := by
  simp only [admissible, or_false, or_true, and_true]
  unfold depends plain damage breaks
  grind [caught]

def rescued : Play := ⟨True,True,False,True⟩

theorem reserve_switch (allow : Prop) :
    (credit covered allow ↔ allow) ∧
    (∀ a, credit clear a ∧ ¬credit idle a ∧ ¬credit miss a) ∧
    ¬breaks covered (caught covered) covered.reserve ∧
    ¬breaks covered False covered.reserve ∧ breaks covered False False := by
  simp [admissible,covered,clear,idle,miss,breaks,caught]

theorem missed :
    plain rescued ∧ rescued.tries ∧ breaks rescued False False ∧
    ¬credit rescued True ∧ ¬p07 (candidate (credit rescued True)) := by
  rw [(interface_rule rescued _).1]
  simp [plain,damage,admissible,rescued,breaks,caught]

theorem supports (allow : Prop) :
    success (candidate (credit p allow)) (happens p) ∧
    p12 (present p (credit p allow)) ∧
    (p07 (present p (credit p allow)) →
     p14 (present p (credit p allow)) → False) := by
  have ok : success (candidate (credit p allow)) (happens p) :=
    fun _ _ proof h => h.2.2.1 proof.2.2.1
  have bridge := derived_bridge _ _ ok
  obtain ⟨_,_,_,_,_,pow,being⟩ := interface_rule p (credit p allow)
  exact ⟨ok,bridge,fun rule => contradiction _ rule pow being bridge⟩

theorem return_to_duty (c : Prop) (s : c → ¬damage p) :
    (p07 (present p c) ↔ ¬damage p) ∧ p12 (present p c) ∧
    (p07 (candidate c) ↔ c) ∧
    (p07 (candidate c) → p13 (present p c) ∧ ¬p12 (candidate c)) := by
  obtain ⟨rule,R,S,B,_,pw,ex⟩ := interface_rule p c
  refine ⟨R.trans ⟨fun h d => s (h d) d, fun n d => (n d).elim⟩,
    B.mpr s,rule,?_⟩
  intro rc
  exact ⟨no_actual_harm _ _ rc pw ex (S.mpr s),
    fun b => contradiction _ rc pw ex b ⟨true,rfl⟩⟩

theorem same_play (allow : Prop) :
    let c := credit covered allow
    p07 (present covered c) ∧ p12 (present covered c) ∧
    (p07 (candidate c) ↔ allow) ∧
    (allow → ¬p15 (present covered c) ∧ p13 (present covered c)) := by
  have n := (reserve_switch allow).2.2.1
  obtain ⟨h,j,r,k⟩ := return_to_duty covered (credit covered allow) (fun _ => n)
  refine ⟨h.mpr n,j,r.trans (reserve_switch allow).1,fun a => ?_⟩
  have u := (reserve_switch allow).1.mpr a
  exact ⟨fun bad => (formula15_iff_empty _).mp bad false true ⟨rfl,rfl,u⟩,
    (k (r.mpr u)).1⟩

/- Martin reuses the slot O for comparative power M. This does not
attribute omnipotence to the finite being. H marks finite preventability. -/
variable {D : Type} (m : Interpretation D) (H : D → Prop)
def withinPower := ∀ x, m.O x → ∀ y, H y → m.C x y

theorem martin (good : p07 m) (power : withinPower m H) (being : p10 m)
    (link : p12 (actual m H)) : p13 (actual m H) := by
  obtain ⟨x,g,o⟩ := being
  exact link ⟨x,fun y b => good x g y b.1 (power x o y b.2)⟩

def limited : Interpretation (Option Bool) where
  inhabited := ⟨none⟩
  G x := x = none
  O x := x = none
  B y := y ≠ none
  C x y := x = none ∧ y = some true
  P x y := x = none ∧ y = some true

def finiteTarget (y : Option Bool) := y = some true

theorem wrong_bridge :
    p07 limited ∧ withinPower limited finiteTarget ∧ p10 limited ∧
    p14 (actual limited finiteTarget) ∧ p12 limited ∧
    ¬p12 (actual limited finiteTarget) ∧ ¬p08 limited := by
  have g : p07 limited := fun _ _ _ _ c => c
  have r : withinPower limited finiteTarget := fun _ h _ t => ⟨h,t⟩
  have b : p10 limited := ⟨none,rfl,rfl⟩
  have e : p14 (actual limited finiteTarget) := ⟨some true,(fun eq => by cases eq),rfl⟩
  refine ⟨g,r,b,e,?_,fun j => martin _ _ g r b j e,?_⟩
  · rintro ⟨x,q⟩ _
    exact Bool.false_ne_true (Option.some.inj (q (some false) (fun eq => by cases eq)).2)
  · exact fun h => Bool.false_ne_true (Option.some.inj (h none rfl (some false)).2)

theorem stable :
    (∀ Q, p12 (actual m Q)) ↔ ∀ x y, m.B y → ¬m.P x y := by
  constructor
  · intro bridges x y b pxy
    apply bridges (fun z => z = y) _ ⟨y,b,rfl⟩
    exact ⟨x,fun _ h => h.2.symm ▸ pxy⟩
  · rintro f Q ⟨x,q⟩ ⟨y,b⟩
    exact f x y b.1 (q y b)

theorem two_uses (occ : D → Prop) (s : success m occ) :
    p12 (actual m occ) ∧ p12 (actual (actual m occ) H) ∧
    (p07 (actual m occ) → withinPower m H → p10 m →
      p13 (actual (actual m occ) H)) := by
  have link := (stable (actual m occ)).mpr (fun x y b q => s x y q b.2) H
  exact ⟨derived_bridge m occ s,link,fun g w b => martin _ _ g w b link⟩

theorem positive :
    let m := present covered (credit covered True)
    let q := fun y : Bool => y = true
    m.P false true ∧ p07 m ∧ withinPower m q ∧ p10 m ∧
    p12 m ∧ p12 (actual m q) ∧ p13 (actual m q) := by
  have c := (reserve_switch True).1.mpr trivial
  obtain ⟨h,b,_⟩ := same_play True
  have w : withinPower (present covered (credit covered True)) (fun y => y = true) :=
    fun _ o _ _ => o
  have t := two_uses _ (fun y : Bool => y = true) _ (supports covered True).1
  exact ⟨⟨rfl,rfl,c⟩,h,w,⟨false,rfl,rfl⟩,b,t.2.1,t.2.2 h w ⟨false,rfl,rfl⟩⟩

end Exchange

end Philosophy.Arguments.ProblemOfEvil
end
