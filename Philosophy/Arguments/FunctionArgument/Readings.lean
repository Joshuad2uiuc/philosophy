module

public import Philosophy.Arguments.FunctionArgument.Reconstruction

/-!
# Aristotle — The function argument

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.FunctionArgument

/-!
## Alternative premises

Should a blocked opportunity and a poorly used opportunity count alike?
-/

namespace Alternatives
open Reconstruction Reconstruction.Mode
abbrev Phase := Fin 3
structure Life where
  canAct : Phase → Prop
  succeeds : Phase → Prop
def record : Record Life Phase where
  active x _ t := x.canAct t
  standard x _ t := x.succeeds t
def perfect : Life := ⟨fun _ => True, fun _ => True⟩
def blocked : Life := ⟨fun t => t ≠ 1, fun t => t ≠ 1⟩
def lapse : Life := ⟨fun _ => True, fun t => t ≠ 1⟩
def once : Life := ⟨fun t => t = 0, fun t => t = 0⟩
def dormant : Life := ⟨fun _ => False, fun _ => False⟩
def allLives (_ : Life) := True
def takes (x : Life) := ∀ t, x.canAct t → Well record reason x t
def sufficient (x : Life) :=
  takes x ∧ ∃ i j, i ≠ j ∧ x.canAct i ∧ x.canAct j
def ahead (x y : Life) := sufficient x ∧ ¬sufficient y

theorem same_activity :
    (∀ t, Well record reason blocked t ↔ Well record reason lapse t) ∧
    Complete record reason perfect ∧ ¬Complete record reason blocked ∧
    ¬Best (Gain record reason) allLives blocked := by
  have full : Complete record reason perfect := fun _ => ⟨True.intro,True.intro⟩
  have gap : ¬ Complete record reason blocked := fun h => (h 1).1 rfl
  exact ⟨fun _ => ⟨fun h => ⟨True.intro,h.2⟩,fun h => ⟨h.2,h.2⟩⟩,
    full,gap,fun h => h.2 perfect True.intro ((comparison full).mpr gap)⟩

theorem sparse :
    takes dormant ∧ takes once ∧ ¬sufficient dormant ∧ ¬sufficient once :=
  ⟨fun _ h => False.elim h, fun _ h => ⟨h,h⟩,
   fun h => by obtain ⟨_,_,_,bad,_⟩ := h.2; exact bad,
   fun h => by obtain ⟨_,_,ne,a,b⟩ := h.2; exact ne (a.trans b.symm)⟩

theorem winners (x : Life) : Best ahead allLives x ↔ sufficient x := by
  have ok : sufficient perfect :=
    ⟨fun _ _ => ⟨True.intro,True.intro⟩,0,1,by decide,True.intro,True.intro⟩
  exact ⟨fun h => Classical.byContradiction (fun no => h.2 perfect True.intro ⟨ok,no⟩),
    fun h => ⟨True.intro,fun _ _ better => better.2 h⟩⟩

theorem discrimination :
    Best ahead allLives blocked ∧ ¬Best ahead allLives lapse ∧
    ¬Promotes record reason ahead := by
  have valid : sufficient blocked :=
    ⟨fun _ h => ⟨h,h⟩, 0,2,by decide, by change (0 : Phase) ≠ 1; decide,
      by change (2 : Phase) ≠ 1; decide⟩
  exact ⟨(winners _).mpr valid, fun h => ((winners _).mp h).1 1 True.intro |>.2 rfl,
    fun promote => (promote perfect blocked
      ((comparison same_activity.2.1).mpr same_activity.2.2.1)).2 valid⟩
end Alternatives

/-!
## Boundary case

Can contemplation take priority without undermining the complete-life requirement?
-/

namespace Boundary
open Reconstruction
open Mode

variable {L T : Type}

/- Use the old rule on growth of excellent coverage. Refine comparisons
inside the complete class only. -/
def refineTop (r : Record L T) (W : L → L → Prop) (x y : L) :=
  Gain r reason x y ∨ (Complete r reason x ∧ Complete r reason y ∧ W x y)

theorem preserves (r : Record L T) (W : L → L → Prop) :
    Promotes r reason (refineTop r W) :=
  fun _ _ g => Or.inl g

theorem best_iff (r : Record L T) (W : L → L → Prop) (S : L → Prop)
    (ideal : Attainable r reason S) (x : L) :
    Best (refineTop r W) S x ↔ Best W (fun y => S y ∧ Complete r reason y) x := by
  constructor
  · intro h
    have full := ((functional_best ideal).mp
      ⟨h.1,fun y sy g => h.2 y sy (Or.inl g)⟩).2
    exact ⟨⟨h.1,full⟩,fun y hy w => h.2 y hy.1 (Or.inr ⟨hy.2,full,w⟩)⟩
  · rintro ⟨⟨sx,hx⟩,best⟩
    refine ⟨sx,?_⟩
    rintro y sy (⟨_,t,_,bad⟩|⟨hy,_,w⟩)
    · exact bad (hx t)
    · exact best y ⟨sy,hy⟩ w

inductive Life where | civic | mixed | scholar | generous | evader | brief
  deriving DecidableEq
open Life

/- These two ordinal comparisons are kept separate. -/
def study : Life → Nat
  | civic => 0
  | mixed | brief => 1
  | scholar | generous => 2
  | evader => 3

def deeds : Life → Nat
  | civic => 4
  | mixed => 3
  | generous => 2
  | scholar | brief => 1
  | evader => 0

def lives : Record Life Bool where
  active _ f _ := f = reason
  standard x _ t := x ≠ brief ∨ t = false

def just (x : Life) := x ≠ evader
def all (_ : Life) := True

def onlyStudy (x y : Life) := study y < study x
def priority (x y : Life) :=
  onlyStudy x y ∨ (study x = study y ∧ deeds y < deeds x)
def joint (x y : Life) :=
  study y ≤ study x ∧ deeds y ≤ deeds x ∧
    (study y < study x ∨ deeds y < deeds x)

theorem full (x : Life) : Complete lives reason x ↔ x ≠ brief := by
  exact ⟨fun h => (h true).2.elim id (fun b => by cases b),
    fun h _ => ⟨rfl,Or.inl h⟩⟩

theorem feasible : Attainable lives reason just :=
  ⟨civic,by unfold just; decide,(full _).mpr (by decide)⟩

theorem reversal :
    Gain lives reason civic brief ∧ priority brief civic ∧
    ¬ Promotes lives reason priority := by
  have h := (comparison ((full civic).mpr (by decide))).mpr
    (fun b => (full brief).mp b rfl)
  exact ⟨h,Or.inl (by unfold onlyStudy; decide),
    fun p => by have := p _ _ h; simp [priority,onlyStudy,study] at this⟩

theorem optional :
    ¬ onlyStudy generous scholar ∧ ¬ onlyStudy scholar generous ∧
    priority generous scholar ∧ joint generous scholar := by
  unfold onlyStudy priority joint
  simp [onlyStudy,study,deeds]

theorem evasion :
    Best (refineTop lives priority) all evader ∧
    ¬ Best (refineTop lives priority) just evader := by
  have any : Attainable lives reason all :=
    ⟨civic,True.intro,(full _).mpr (by decide)⟩
  refine ⟨(best_iff _ _ _ any _).mpr ⟨⟨True.intro,(full _).mpr (by decide)⟩,?_⟩,
    fun h => h.1 rfl⟩
  intro y _
  cases y <;> simp [priority,onlyStudy,study,deeds]

theorem split :
    Best (refineTop lives priority) just generous ∧
    ¬ Best (refineTop lives priority) just mixed ∧
    Best (refineTop lives joint) just mixed ∧
    Best (refineTop lives joint) just generous ∧
    ¬ Best (refineTop lives joint) just scholar := by
  simp only [best_iff lives _ just feasible]
  refine ⟨⟨⟨by unfold just; decide,(full _).mpr (by decide)⟩,?_⟩,
    fun h => h.2 generous ⟨by unfold just; decide,(full _).mpr (by decide)⟩
      (Or.inl (by unfold onlyStudy; decide)),
    ⟨⟨by unfold just; decide,(full _).mpr (by decide)⟩,?_⟩,
    ⟨⟨by unfold just; decide,(full _).mpr (by decide)⟩,?_⟩,
    fun h => h.2 generous ⟨by unfold just; decide,(full _).mpr (by decide)⟩
      optional.2.2.2⟩
  all_goals
    intro y h
    cases y <;> simp_all [priority,onlyStudy,joint,study,deeds,just]

theorem priority_chain : priority scholar mixed ∧ priority mixed civic ∧
    ¬ joint scholar mixed ∧ ¬ joint mixed scholar := by
  simp [priority,onlyStudy,joint,study,deeds]

theorem return_to_function (W : Life → Life → Prop) (x : Life)
    (best : Best (refineTop lives W) just x) :
    Complete lives reason x :=
  ergon Lives.repertoire True.intro True.intro True.intro ⟨id,id⟩
    Lives.example_ergon.1 feasible (preserves _ _) best

def pair (x : Life) := x = civic ∨ x = brief

theorem missing_bridge :
    Attainable lives reason pair ∧ Best priority pair brief ∧
    ¬ Complete lives reason brief ∧ Best (refineTop lives priority) pair civic := by
  have available : Attainable lives reason pair :=
    ⟨civic,Or.inl rfl,(full _).mpr (by decide)⟩
  refine ⟨available,⟨Or.inr rfl,?_⟩,fun h => (full _).mp h rfl,
    (best_iff _ _ _ available _).mpr ⟨⟨Or.inl rfl,(full _).mpr (by decide)⟩,?_⟩⟩
  · rintro y (rfl|rfl) <;> simp [priority,onlyStudy,study,deeds]
  · rintro y ⟨(rfl|rfl),hy⟩
    · simp [priority,onlyStudy]
    · exact ((full _).mp hy rfl).elim

/- Minimal dominance on menus with attainable complete lives. -/
theorem top_only (r : Record L T) (W : L → L → Prop) (ir : ∀ x, ¬W x x) :
    (∀ S x, Attainable r reason S → Best W S x → Complete r reason x) ↔
    (∀ a b, Complete r reason a → ¬ Complete r reason b → W a b) := by
  constructor
  · intro h a b full bad
    apply Classical.byContradiction
    intro miss
    apply bad
    apply h (fun x => x = a ∨ x = b) b ⟨a,Or.inl rfl,full⟩
    refine ⟨Or.inr rfl,?_⟩
    rintro y (rfl|rfl)
    · exact miss
    · exact ir _
  · rintro h S x ⟨a,ok,good⟩ best
    exact Classical.byContradiction (fun bad => best.2 a ok (h a x good bad))

def threshold (x y : Lives.Life) :=
  Complete Lives.history reason x ∧ ¬ Complete Lives.history reason y

theorem weaker :
    (∀ S x, Attainable Lives.history reason S → Best threshold S x →
      Complete Lives.history reason x) ∧
    ¬ Promotes Lives.history reason threshold := by
  refine ⟨(top_only _ _ (fun _ h => h.2 h.1)).mpr (fun _ _ g b => ⟨g,b⟩),?_⟩
  intro h
  have better : Gain Lives.history reason Lives.Life.brief Lives.Life.dormant :=
    (Lives.placement _ _).mpr (by unfold Lives.ahead; decide)
  have bad := (Lives.full _).mp (h _ _ better).1
  rcases bad with h|h <;> cases h

end Boundary

/-!
## Related arguments

Can virtue guarantee a life no other life improves on if fortune affects action and outcomes?
-/

namespace Exchange
open Reconstruction

open Mode Lives Lives.Life

variable {L : Type} {S H : L → Prop} {W wish : L → L → Prop}

-- A preference is directed to exchanging one's entire life for another.
def responds (S H : L → Prop) (W wish : L → L → Prop) :=
  ∀ x, H x → ∀ y, S y → W y x → wish y x
def content (S H : L → Prop) (wish : L → L → Prop) :=
  ∀ x, H x → ∀ y, S y → ¬ wish y x

theorem exchange (inhabits : ∀ x, H x → S x)
    (r : responds S H W wish) (c : content S H wish) :
    ∀ x, H x → Best W S x :=
  fun x h => ⟨inhabits x h,fun y s w => c x h y s (r x h y s w)⟩

theorem compatibility (inhabits : ∀ x, H x → S x) :
    (∃ p, responds S H W p ∧ content S H p) ↔ (∀ x, H x → Best W S x) := by
  constructor
  · rintro ⟨p,r,c⟩
    exact exchange inhabits r c
  · exact fun h => ⟨W,fun _ _ _ _ a => a,fun x hx => (h x hx).2⟩

def good := Complete history reason

theorem necessity (W : Life → Life → Prop) (promo : Promotes history reason W)
    (x : Life) (b : Best W free x) : good x :=
  ergon repertoire True.intro True.intro True.intro ⟨id,id⟩ example_ergon.1 ideal promo b

theorem alternatives :
    (∀ x, Best (ahead bonus) free x → good x) ∧
    (∀ x, Best (ahead merit) free x → good x) ∧
    (∃ p, responds free good (ahead merit) p ∧ content free good p) ∧
    ¬ (∃ p, responds free good (ahead bonus) p ∧ content free good p) := by
  refine ⟨necessity _ breaks_tie.1,necessity _ example_ergon.2.1,
    (compatibility (fun _ _ => True.intro)).mpr ?_,fun h =>
      breaks_tie.2.2 ((compatibility (fun _ _ => True.intro)).mp h steady breaks_tie.2.1)⟩
  intro x hx
  rcases (full x).mp hx with rfl | rfl
  · exact example_ergon.2.2.1
  · exact ⟨True.intro,fun y _ => by cases y <;> simp [ahead,merit]⟩

def sufficient (x : Life) := good x ∧ x ≠ steady

theorem disaster :
    (∀ x, sufficient x ↔ Best (ahead bonus) free x) ∧
    sufficient lucky ∧ good steady ∧ ¬sufficient steady ∧
    (∃ p, responds free sufficient (ahead bonus) p ∧ content free sufficient p) := by
  have t : ∀ x, sufficient x ↔ Best (ahead bonus) free x := by
    intro x
    constructor
    · rintro ⟨c,n⟩
      rcases (full x).mp c with e | rfl
      · exact (n e).elim
      · exact ⟨True.intro,fun y _ => by cases y <;> simp [ahead,bonus]⟩
    · rintro b
      exact ⟨alternatives.1 _ b,fun e => breaks_tie.2.2 (e ▸ b)⟩
  exact ⟨t,⟨(full _).mpr (.inr rfl),by intro h; cases h⟩,breaks_tie.2.1,fun h => h.2 rfl,
    (compatibility (fun _ _ => True.intro)).mpr (fun x => (t x).mp)⟩

-- Interpret Brief's second missed achievement as a storm.
def steering : Record Life Bool where
  active := history.active
  standard _ _ _ := True
def arrival (x : Life) (t : Bool) := x ≠ brief ∨ t = false
def skilled := Complete steering reason
def score : Life → Nat | dormant => 0 | _ => 1

theorem voyage (x : Life) :
    (good x ↔ skilled x ∧ ∀ t, arrival x t) ∧ (skilled x ↔ x ≠ dormant) := by
  cases x <;> simp [good,skilled,Complete,Well,steering,history,arrival]

theorem storm :
    Well history reason brief false ∧ ¬ Well history reason brief true ∧
    (∀ t, Well steering reason brief t) ∧
    Gain history reason steady brief ∧ ¬ Gain steering reason steady brief := by
  simp [Gain,Well,history,steering]

theorem pilot :
    Promotes steering reason (ahead score) ∧
    (∀ x, skilled x ↔ Best (ahead score) free x) ∧
    ¬ Promotes history reason (ahead score) := by
  constructor
  · intro x y g
    cases x <;> cases y <;> simp_all [Gain,Well,history,steering,ahead,score]
  constructor
  · intro x
    rw [(voyage x).2]
    constructor
    · intro h
      exact ⟨True.intro,fun y _ => by cases x <;> cases y <;> simp_all [ahead,score]⟩
    · rintro h rfl
      exact h.2 steady True.intro (by simp [ahead,score])
  · exact fun h => (Nat.lt_irrefl 1) (h _ _ storm.2.2.2.1)

theorem restored (x : Life) (b : Best (ahead score) free x) :
    Complete steering reason x :=
  ergon repertoire True.intro True.intro True.intro ⟨id,id⟩ example_ergon.1
    ⟨brief,True.intro,storm.2.2.1⟩ pilot.1 b

theorem clash (R : Life → Life → Prop) (h : Promotes history reason R) :
    ¬ (∃ p, responds free skilled R p ∧ content free skilled p) := by
  rintro ⟨p,r,c⟩
  exact (exchange (fun _ _ => True.intro) r c brief storm.2.2.1).2
    steady True.intro (h _ _ storm.2.2.2.1)

-- Use the absence of any excellent achievement as a proxy for misery.
def miserable (x : Life) := ∀ t, ¬ Well history reason x t

theorem weak_reading :
    (∀ x, skilled x → ¬ miserable x) ∧ miserable dormant ∧
    skilled brief ∧ ¬Best (ahead merit) free brief ∧
    (∃ p, responds free skilled (ahead score) p ∧ content free skilled p) := by
  refine ⟨?_,?_,storm.2.2.1,fun b =>
      b.2 steady True.intro ((placement _ _).mp storm.2.2.2.1),
      (compatibility (fun _ _ => True.intro)).mpr (fun x => (pilot.2.1 x).mp)⟩
  · exact fun x s m => m false ⟨((voyage x).2.mp s),.inr rfl⟩
  · simp [miserable,Well,history]

variable {T : Type}
def product (r : Record L T) (met : L → T → Prop) : Record L T :=
  {r with standard := fun x f t => r.standard x f t ∧ met x t}

theorem outcome_bridge (r : Record L T) (met : L → T → Prop)
    (rank : Promotes (product r met) reason W)
    (top : Attainable (product r met) reason S)
    (equal : ∀ x, S x → Complete (product r met) reason x → Best W S x) :
    (∃ p, responds S (fun x => S x ∧ Complete r reason x) W p ∧
      content S (fun x => S x ∧ Complete r reason x) p) ↔
    ∀ x, S x → Complete r reason x → ∀ t, met x t := by
  rw [compatibility (fun _ h => h.1)]
  constructor
  · intro h x s f t
    have done := ergon repertoire True.intro True.intro True.intro ⟨id,id⟩
      example_ergon.1 top rank (h x ⟨s,f⟩)
    exact (done t).2.2
  · rintro xchange x ⟨s,f⟩
    exact equal x s (fun t => ⟨(f t).1,(f t).2,xchange x s f t⟩)

theorem fair_weather :
    (∀ x, x ≠ brief → skilled x → ∀ t, arrival x t) ∧
    (∀ x, x ≠ brief → (skilled x ↔ good x)) ∧
    ¬ (∀ t, arrival brief t) := by
  refine ⟨fun _ a _ _ => .inl a,fun x a => ?_,fun h => ?_⟩
  · rw [(voyage x).1]
    exact ⟨fun h => ⟨h,fun _ => .inl a⟩,fun h => h.1⟩
  · rcases h true with n | e
    · exact n rfl
    · cases e

def calm (x : Life) := x ≠ brief

theorem calm_bonus :
    (∀ x, calm x → skilled x → ∀ t, arrival x t) ∧
    Attainable (product steering arrival) reason calm ∧
    Promotes (product steering arrival) reason (ahead bonus) ∧
    Best (ahead bonus) calm lucky ∧
    ¬(∃ p, responds calm (fun x => calm x ∧ skilled x) (ahead bonus) p ∧
      content calm (fun x => calm x ∧ skilled x) p) := by
  refine ⟨fair_weather.1,⟨steady,(by intro h; cases h),?_⟩,?_,
    ⟨(by intro h; cases h),fun y _ => by cases y <;> simp [ahead,bonus]⟩,?_⟩
  · simp [Complete,Well,product,steering,history,arrival]
  · intro a b h
    apply breaks_tie.1
    simpa [Gain,Well,product,steering,history,arrival] using h
  · rintro ⟨p,r,c⟩
    have hs : calm steady ∧ skilled steady := ⟨(by intro h; cases h),
      (voyage _).2.mpr (by intro h; cases h)⟩
    exact c steady hs lucky (by intro h; cases h)
      (r steady hs lucky (by intro h; cases h) (by simp [ahead,bonus]))
end Exchange

end Philosophy.Arguments.FunctionArgument
end
