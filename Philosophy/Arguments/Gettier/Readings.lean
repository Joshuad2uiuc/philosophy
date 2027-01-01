module

public import Philosophy.Arguments.Gettier.Reconstruction

/-!
# Gettier — Justified true belief

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Gettier

/-!
## Alternative premises

Can an accurate but unused report that Brown is in Barcelona rescue Smith’s inference from
apparent Ford ownership?
-/

namespace Alternatives
open Reconstruction Reconstruction.Access Reconstruction.Ford

/-- An alternative relation independent of the route cannot distinguish
two justified, adopted routes to the same conclusion at a given world. -/
theorem same_verdict {W O : Type} {m : Evidence W O} {w : W} {p : Claim W}
    {a b : Route W O p} (ha : a.JB m w) (hb : b.JB m w) (r : Relation W) :
    Knowledge m r w a ↔ Knowledge m r w b :=
  ⟨fun h => ⟨hb,h.2⟩, fun h => ⟨ha,h.2⟩⟩

/-- Counterfactual addition to the story. The new readout gives Brown's
actual location. The normality assumption for the car stays fixed. -/
abbrev Reading := Signal × City
def enriched : Evidence World Reading where
  signal := fun w => (observe w,w.brown)
  normal := ordinary
  available := by
    intro w
    obtain ⟨eq,ok,_⟩ := representative_facts (observe w) w.brown
    exact ⟨representative (observe w) w.brown,Prod.ext eq rfl,ok⟩

abbrev goal := disj .barcelona
def car : Route World Reading goal :=
  (Route.start (p:=f) (fun o : Reading => cues o.1)).infer
    (f_to_disj .barcelona) (fun _ => True)
def city : Route World Reading goal :=
  (Route.start (p:=fun w : World => w.brown = .barcelona)
    (fun o : Reading => o.2 = .barcelona)).infer
      (fun _ h => Or.inr h) (fun _ => True)

theorem enriched_control :
    Knowledge enriched enriched.Same actual car ∧
    Knowledge enriched enriched.Same actual city := by
  have loc : ∀ v, enriched.Same actual v → v.brown = .barcelona :=
    fun _ h => congrArg Prod.snd h
  have both : Box enriched.Same actual goal := fun v h => Or.inr (loc v h)
  have support : enriched.Supported actual f :=
    fun v h => (adopted .barcelona).2 v ⟨congrArg Prod.fst h.1,h.2⟩
  exact ⟨⟨⟨⟨⟨rfl,rfl⟩,True.intro⟩,support⟩,both⟩,
    ⟨⟨⟨rfl,True.intro⟩,fun v h => loc v h.1⟩,both⟩⟩

/-- For these two policies the acceptance region coincides exactly
with matching the component on which the route relies at the actual world. -/
theorem projection (v : World) :
    (car.Believes enriched v ↔ observe v = observe actual) ∧
    (city.Believes enriched v ↔ v.brown = actual.brown) := by
  constructor
  · change (cues (observe v) ∧ True) ↔ observe v = Signal.mk true true
    cases e : observe v with
    | mk a b => simp [cues]
  · exact ⟨fun h => h.1,fun h => ⟨h,True.intro⟩⟩

/-- Which worlds must the chosen proximity standard admit?
No seriality or symmetry is assumed for this sensitivity test. -/
def error (v : World) := observe v = observe actual ∧ ¬ f v ∧ v.brown ≠ .barcelona

theorem boundary (near : Relation World) :
    city.Safe enriched actual near ∧
    (car.Safe enriched actual near ↔ ∀ v, near actual v → ¬ error v) := by
  refine ⟨fun v _ hv => Or.inr ((projection v).2.mp hv),?_,?_⟩
  · intro safe v close bad
    exact (safe v close ((projection v).1.mpr bad.1)).elim bad.2.1 bad.2.2
  · intro no v close accepts
    apply Classical.byContradiction
    intro wrong
    exact no v close ⟨(projection v).1.mp accepts, fun h => wrong (Or.inl h),
      fun h => wrong (Or.inr h)⟩

theorem near_miss (near : Relation World) (includes : near actual miss) :
    ¬ car.Safe enriched actual near ∧ city.Safe enriched actual near :=
  ⟨fun h => setup.falseGoal (h miss includes ((projection miss).1.mpr rfl)),
    (boundary near).1⟩

theorem fixed_readout :
    ¬ enriched.Same actual miss ∧ car.Safe enriched actual enriched.Same ∧
      city.Safe enriched actual enriched.Same :=
  ⟨fun h => setup.falseGoal (enriched_control.1.2 miss h),
   fun v h _ => enriched_control.1.2 v h, (boundary _).1⟩

inductive Basis where | ride | location
open Basis
def policy : Basis → Route World Reading goal
  | ride => car
  | location => city
def adequate (b : Basis) : Prop :=
  (policy b).JB enriched actual ∧ (policy b).Safe enriched actual (fun _ _ => True)

theorem policies : ¬ adequate ride ∧ adequate location := by
  constructor
  · intro h
    exact setup.falseGoal (h.2 miss True.intro ((projection miss).1.mpr rfl))
  · exact ⟨enriched_control.2.1,fun v _ hv => Or.inr ((projection v).2.mp hv)⟩

/-- A menu of executable policies differs from which reasons the
thinker endorses for this belief. The same policy can remain unused. -/
def possibleRescue := ∃ b, adequate b
def someUsed (used : Basis → Prop) := ∃ b, used b ∧ adequate b
def allUsed (used : Basis → Prop) := (∃ b, used b) ∧ ∀ b, used b → adequate b

theorem endorsement (used : Basis → Prop) :
    possibleRescue ∧ (someUsed used ↔ used location) ∧
    (allUsed used ↔ used location ∧ ¬ used ride) := by
  obtain ⟨bad,good⟩ := policies
  have one : someUsed used ↔ used location := by
    constructor
    · rintro ⟨b,h,ok⟩
      cases b with
      | ride => exact (bad ok).elim
      | location => exact h
    · exact fun h => ⟨location,h,good⟩
  refine ⟨⟨location,good⟩,one,?_,?_⟩
  · rintro ⟨⟨b,h⟩,all⟩
    exact ⟨one.mp ⟨b,h,all b h⟩,fun r => bad (all ride r)⟩
  · rintro ⟨h,no⟩
    refine ⟨⟨location,h⟩,?_⟩
    intro b hb
    cases b with
    | ride => exact (no hb).elim
    | location => exact good

theorem mixed :
    ¬ someUsed (fun b => b = ride) ∧ someUsed (fun _ => True) ∧
    ¬ allUsed (fun _ => True) ∧ allUsed (fun b => b = location) := by
  refine ⟨fun h => ?_, (endorsement _).2.1.mpr True.intro,
    fun h => ((endorsement _).2.2.mp h).2 True.intro, (endorsement _).2.2.mpr ⟨rfl,?_⟩⟩
  · exact Basis.noConfusion ((endorsement (fun b => b = ride)).2.1.mp h)
  · intro contra
    cases contra

end Alternatives

/-!
## Boundary case

Can Smith’s false Boston disjunction count against his true Barcelona disjunction even if
Barcelona stays true nearby?
-/

namespace Boundary
open Reconstruction Reconstruction.Ford Reconstruction.Access

def covers (R : Relation World) (w : World) (family : City → Prop) : Prop :=
  ∀ c, family c → (reasoning c).Safe evidence w R

def focal (c : City) : Prop := c = .barcelona
def siblings (_ : City) : Prop := True

theorem focal_iff (R : Relation World) (w : World) :
    covers R w focal ↔ (reasoning .barcelona).Safe evidence w R :=
  ⟨fun h => h _ rfl, fun h c e => by cases e; exact h⟩

theorem two_outputs (R : Relation World) (w : World) (family : City → Prop)
    {a b : City} (ha : family a) (hb : family b) (ab : a ≠ b)
    (pa : picked a (observe w)) (pb : picked b (observe w)) :
    covers R w family ↔ start.Safe evidence w R := by
  constructor
  · intro h v hv accepts
    have x := h a ha v hv ⟨accepts, pa⟩
    have y := h b hb v hv ⟨accepts, pb⟩
    rcases x with owner | atA
    · exact owner
    rcases y with owner | atB
    · exact owner
    exact (ab (atA.symm.trans atB)).elim
  · exact fun h _ _ v hv accepted => .inl (h v hv accepted.1)

theorem cluster_iff (R : Relation World) (w : World) :
    covers R w siblings ↔ start.Safe evidence w R :=
  two_outputs R w siblings (a := .boston) (b := .barcelona) trivial trivial
    (by decide) (.inl rfl) (.inr (.inl rfl))

theorem first_return :
    covers (narrow evidence) actual focal ∧
    ¬ covers evidence.Same actual focal ∧
    ¬ covers (narrow evidence) actual siblings ∧
    ¬ covers evidence.Same actual siblings := by
  have h := (safety (narrow_ok evidence)).mp original_cases.2.1
  exact ⟨(focal_iff _ _).mpr h.2,
    fun k => not_safe_at _ rfl ((focal_iff _ _).mp k),
    fun k => no_ownership _ ((cluster_iff _ _).mp k actual (.inl rfl) (adopted _).1),
    fun k => no_ownership _ ((cluster_iff _ _).mp k actual rfl (adopted _).1)⟩

def selected (family : City → Prop) (c : City) : Route World Signal (disj c) :=
  start.infer (f_to_disj c) (fun o => picked c o ∧ family c)

theorem selection_iff (R : Relation World) (w : World) (family : City → Prop) :
    (∀ c, (selected family c).Safe evidence w R) ↔ covers R w family :=
  ⟨fun h c hc v hv t => h c v hv ⟨t.1, t.2, hc⟩,
   fun h c v hv t => h c t.2.2 v hv ⟨t.1, t.2.1⟩⟩

def other (R : Relation World) (w v : World) : Prop := R w v ∧ v ≠ w

def borrowed : World := ⟨true, .borrowedFord, false, .barcelona⟩

def expanded (w v : World) : Prop := narrow evidence w v ∨ (w = actual ∧ v = borrowed)

theorem expanded_ok : Admissible evidence expanded := by
  refine ⟨fun _ => .inl (.inl rfl), fun _ _ h => .inl (.inr h), ?_⟩
  rintro w v (n | ⟨rfl, rfl⟩)
  · exact (narrow_ok evidence).respects _ _ n
  · rfl

theorem normal_control :
    (∃ v, other (narrow evidence) actual v ∧ start.Believes evidence v ∧ f v) ∧
    covers (other (narrow evidence)) actual siblings ∧
    covers (other (narrow evidence)) actual focal := by
  have normal := start.warrants_support evidence actual (adopted _).2
  have s : start.Safe evidence actual (other (narrow evidence)) :=
    fun v hv _ => normal v (hv.1.resolve_left hv.2)
  obtain ⟨v, hv, _⟩ := location_open actual .boston
  have owner := normal v hv
  have ne : v ≠ actual := fun eq => no_ownership _ (eq ▸ owner : f actual)
  have cov := (cluster_iff _ _).mpr s
  exact ⟨⟨v, ⟨.inr hv, ne⟩, (start.same_method evidence actual hv.1).mpr (adopted _).1,
    owner⟩, cov, fun c _ => cov c trivial⟩

theorem borrowed_split :
    other expanded actual borrowed ∧
    Knowledge evidence expanded actual (reasoning .barcelona) ∧
    covers (other expanded) actual focal ∧
    ¬ covers (other expanded) actual siblings ∧
    ¬ start.Safe evidence actual (other expanded) := by
  have edge : other expanded actual borrowed :=
    ⟨.inr ⟨rfl, rfl⟩, by intro e; cases e⟩
  have no : ¬ f borrowed := by simp [f, borrowed]
  have fail : ¬ start.Safe evidence actual (other expanded) :=
    fun h => no (h borrowed edge ⟨rfl, rfl⟩)
  have k : Knowledge evidence expanded actual (reasoning .barcelona) := by
    refine ⟨all_three.2.1, ?_⟩
    rintro v (n | ⟨_, rfl⟩)
    · exact original_cases.2.1.2 v n
    · exact .inr rfl
  exact ⟨edge, k, (focal_iff _ _).mpr (fun v hv _ => k.2 v hv.1),
    fun c => fail ((cluster_iff _ _).mp c), fail⟩

theorem choice_return :
    (selected focal .barcelona).JTB evidence actual ∧
    ¬ (selected focal .boston).Believes evidence actual ∧
    (∀ c, (selected focal c).Safe evidence actual (other expanded)) ∧
    ¬ (∀ c, (selected siblings c).Safe evidence actual (other expanded)) ∧
    ¬ start.Safe evidence actual (other expanded) := by
  obtain ⟨_, _, focalSafe, bad, prior⟩ := borrowed_split
  exact ⟨⟨⟨⟨(adopted _).1, .inr (.inl rfl), rfl⟩, (adopted _).2⟩, .inr rfl⟩,
    fun h => City.noConfusion h.2.2, (selection_iff _ _ _).mpr focalSafe,
    fun h => bad ((selection_iff _ _ _).mp h), prior⟩
theorem boston_control :
    other evidence.Same actual miss ∧
    ¬ covers (other evidence.Same) actual focal ∧
    ¬ covers (other evidence.Same) actual siblings := by
  have e : other evidence.Same actual miss := ⟨rfl, by intro h; cases h⟩
  have h := not_safe_at _ e
  exact ⟨e, fun c => h ((focal_iff _ _).mp c), fun c => h (c .barcelona trivial)⟩
end Boundary

/-!
## Related arguments

Can the good result of a miscount coexist with Gettier’s verdicts on Smith’s deductions?
-/

namespace Exchange
open Reconstruction Reconstruction.Access
variable {W O : Type} {p q : Claim W} {m : Evidence W O} {w : W}

/-- A candidate surrogate weaker than the false premise but strictly
stronger than the conclusion. Its availability does not establish its use. -/
def Middle (m : Evidence W O) (w : W) (p q r : Claim W) :=
  Entails p r ∧ Entails r q ∧ r w ∧ m.Supported w r ∧
    ¬ Entails r p ∧ ¬ Entails q r

def Substitute (m : Evidence W O) (w : W) (p q : Claim W) :=
  ∃ r, Middle m w p q r

theorem available (support : m.Supported w p) (err : ¬ p w)
    (trueQ : q w) (step : Entails p q) :
    Substitute m w p q ↔ ∃ v, q v ∧ ¬ p v ∧ v ≠ w := by
  constructor
  · rintro ⟨r,a,_,b,_,_,strict⟩
    apply Classical.byContradiction
    intro none
    apply strict
    intro v hv
    by_cases h : p v
    · exact a v h
    by_cases eq : v = w
    · exact eq.symm ▸ b
    exact (none ⟨v,hv,h,eq⟩).elim
  rintro ⟨v,yes,no,other⟩
  refine ⟨fun i => p i ∨ i = w,fun _ h => .inl h,?_,.inr rfl,
    fun i h => .inl (support i h),fun h => err (h w (.inr rfl)),?_⟩
  · rintro j (h|rfl)
    · exact step _ h
    exact trueQ
  exact fun h => other ((h v yes).resolve_left no)

def eitherWinner (i : Job.World) :=
  Job.d i ∨ (i.winner = .smith ∧ i.coins .smith = 10)
def rental (i : Ford.World) :=
  Ford.f i ∨ (i.ride = .rentedFord ∧ i.brown = .barcelona)

theorem job_middle :
    Middle Job.evidence Job.actual Job.d Job.e eitherWinner ∧
    ¬ Job.evidence.Supported Job.actual (fun v => v.coins .smith = 10) := by
  refine ⟨⟨fun _ h => .inl h,?_,.inr ⟨rfl,rfl⟩,
    fun i h => .inl (Job.setup.grounded.2 i h),
    fun h => Job.setup.falsePremise (h _ (.inr ⟨rfl,rfl⟩)),?_⟩,
    (Job.unaware_of_own_count _).1⟩
  · rintro v (h|⟨a,b⟩)
    · exact Job.d_to_e v h
    unfold Job.e
    rw [a]
    exact b
  intro h
  rcases h (Job.scenario (.other 0) 10) rfl with a|a <;> cases a.1

theorem ford_middle :
    Middle Ford.evidence Ford.actual Ford.f (Ford.disj .barcelona) rental ∧
    ¬ Ford.evidence.Supported Ford.actual (fun v => v.brown = .barcelona) := by
  refine ⟨⟨fun _ h => .inl h,fun _ h => h.imp_right And.right,.inr ⟨rfl,rfl⟩,
    fun i h => .inl (Ford.setup.grounded.2 i h),
    fun h => Ford.setup.falsePremise (h _ (.inr ⟨rfl,rfl⟩)),?_⟩,?_⟩
  · intro h
    rcases h ⟨true,.borrowedFord,false,.barcelona⟩ (.inr rfl) with (a|a)|a
    · cases a
    · cases a
    cases a.1
  intro h
  have z := h ⟨true,.ownedFord,false,.boston⟩ ⟨rfl,fun _ => .inl rfl⟩
  cases z

def certified (m : Evidence W O) (R : Relation W) (w : W) (p q : Claim W) :=
  ∃ r, Middle m w p q r ∧ Box R w r

theorem required (R : Relation W) (good : certified m R w p q) :
    Box R w q := by
  obtain ⟨_,h,safe⟩ := good
  exact box_mono safe h.2.1

theorem smith :
    certified Job.evidence (narrow Job.evidence) Job.actual Job.d Job.e ∧
    ¬ certified Job.evidence Job.evidence.Same Job.actual Job.d Job.e ∧
    certified Ford.evidence (narrow Ford.evidence) Ford.actual Ford.f (Ford.disj .barcelona) ∧
    ¬ certified Ford.evidence Ford.evidence.Same Ford.actual Ford.f (Ford.disj .barcelona) := by
  have weak {W O : Type} {m : Evidence W O} {w : W} {p q : Claim W} (r : Claim W) (h : Middle m w p q r) : certified m (narrow m) w p q := by
    refine ⟨r,h,?_⟩
    rintro v (rfl|e)
    · exact h.2.2.1
    exact h.2.2.2.1 _ e
  exact ⟨weak _ job_middle.1,fun h => Job.case_i.unknown (required _ h),
    weak _ ford_middle.1,fun h => Ford.case_ii.unknown (required _ h)⟩

theorem incidental {R : Relation W} (adm : Admissible m R)
    (support : m.Supported w p) (err : ¬ p w) (step : Entails p q)
    (outside : ∃ v, q v ∧ ¬ p v ∧ ¬ m.Same w v) :
    certified m R w p q ↔ Box R w q := by
  refine ⟨required R,?_⟩
  intro safe
  obtain ⟨v,hq,hp,out⟩ := outside
  refine ⟨fun i => p i ∨ R w i,⟨fun _ h => .inl h,
    fun i h => h.elim (step i) (safe i),.inr (adm.reflexive _),
    fun i h => .inl (support i h),fun h => err (h _ (.inr (adm.reflexive _))),
    fun h => out (adm.respects w v ((h v hq).resolve_left hp))⟩,fun _ h => .inr h⟩

namespace Talk
abbrev Tally := Nat × Nat
def room : Evidence Tally Nat where
  signal := Prod.fst
  normal x := x.2 = x.1
  available x := ⟨(x.1,x.1),rfl,rfl⟩

def exact53 (v : Tally) := v.2 = 53
def enough (copies : Nat) (v : Tally) := v.2 ≤ copies
def actual : Tally := (53,52)
def prior : Route Tally Nat exact53 := .start (fun o => o = 53)

theorem step {c : Nat} (le : 53 ≤ c) : Entails exact53 (enough c) := by
  intro x h
  change x.2 = 53 at h
  unfold enough
  exact h.symm ▸ le

def inference {c : Nat} (le : 53 ≤ c) := prior.infer (step le) (fun _ => True)

def reach (missed extra : Nat) (w v : Tally) :=
  v = w ∨ (v.1 = w.1 ∧ v.2 ≤ w.1 + missed ∧ w.1 ≤ v.2 + extra)

theorem admissible (x y : Nat) : Admissible room (reach x y) := by
  refine ⟨fun _ => .inl rfl,?_,?_⟩
  · rintro w v ⟨h,o⟩
    change v.1 = w.1 at h
    change v.2 = v.1 at o
    exact .inr ⟨h,by omega,by omega⟩
  rintro w v (rfl|h)
  · rfl
  exact h.1

theorem belief {c : Nat} (le : 53 ≤ c) :
    (inference le).JTB room actual ∧ ¬ (inference le).TrueLemmas actual ∧
      ¬ Knowledge room room.Same actual (inference le) := by
  have j : prior.JB room actual :=
    ⟨rfl,fun _ h => Eq.trans h.2 h.1⟩
  refine ⟨⟨prior.closes _ _ j _ _ trivial,Nat.le_trans (by change 52 ≤ 53; decide) le⟩,
    fun h => (show 52 ≠ 53 by decide) h.1,?_⟩
  intro k
  exact Nat.not_succ_le_self c (k.2 (53,c+1) rfl)

theorem margin {c : Nat} (le : 53 ≤ c) (missed extra : Nat) :
    Knowledge room (reach missed extra) actual (inference le) ↔ 53 + missed ≤ c := by
  constructor
  · intro k
    exact k.2 (53,53+missed) (.inr ⟨rfl,Nat.le_refl _,by change 53 ≤ 53 + missed + extra; omega⟩)
  intro limit
  refine ⟨(belief le).1.1,?_⟩
  rintro v (rfl|h)
  · exact (belief le).1.2
  exact Nat.le_trans h.2.1 limit

theorem warfield :
    Knowledge room (reach 1 1) actual (inference (c := 100) (by decide)) ∧
    ¬ Knowledge room (reach 1 1) actual (inference (c := 53) (by decide)) ∧
    Knowledge room (reach 0 40) actual (inference (c := 53) (by decide)) ∧
    ¬ Knowledge room (reach 48 1) actual (inference (c := 100) (by decide)) ∧
    ¬ (inference (c := 100) (by decide)).TrueLemmas actual := by
  simp only [margin]
  exact ⟨by decide,by decide,by decide,by decide,(belief _).2.1⟩

theorem upper (c k missed extra : Nat) :
    (Middle room actual exact53 (enough c) (enough k) ∧
      Box (reach missed extra) actual (enough k)) ↔ 53 + missed ≤ k ∧ k < c := by
  constructor
  · rintro ⟨h,r⟩
    refine ⟨r (53,53+missed) (.inr ⟨rfl,Nat.le_refl _,by change 53 ≤ 53 + missed + extra; omega⟩),?_⟩
    apply Nat.gt_of_not_le
    intro bad
    exact h.2.2.2.2.2 (fun _ le => Nat.le_trans le bad)
  rintro ⟨h,lt⟩
  have lower : 53 ≤ k := by omega
  have extraPerson : enough k actual := by change 52 ≤ k; omega
  refine ⟨⟨step lower,fun _ e => Nat.le_trans e (Nat.le_of_lt lt),extraPerson,
    fun x z => step lower x (Eq.trans z.2 z.1),
    fun r => (show 52 ≠ 53 by decide) (r actual extraPerson),?_⟩,
    ((margin lower missed extra).mpr h).2⟩
  intro bad
  exact (Nat.not_le_of_gt lt) (bad (53,c) (Nat.le_refl _))

theorem exact_capacity :
    certified room (reach 1 1) actual exact53 (enough 100) ∧
    certified room (reach 1 1) actual exact53 (enough 54) ∧
    ¬ ∃ k, Middle room actual exact53 (enough 54) (enough k) ∧
      Box (reach 1 1) actual (enough k) := by
  refine ⟨⟨enough 54,(upper ..).mpr ⟨by decide,by decide⟩⟩,?_,?_⟩
  · apply (incidental (admissible ..) (fun _ h => Eq.trans h.2 h.1)
      (show ¬ exact53 actual from (show 52 ≠ 53 by decide)) (step (by decide))
      ⟨(0,52),by change 52 ≤ 54; decide,by change 52 ≠ 53; decide,by change 0 ≠ 53; decide⟩).mpr
    exact ((margin (c := 54) (by decide) 1 1).mpr (by decide)).2
  rintro ⟨k,h⟩
  obtain ⟨le,lt⟩ := (upper ..).mp h
  omega

end Talk

namespace Coins
open Job

def turns (n : Nat) (w v : World) :=
  narrow evidence w v ∨ (evidence.Same w v ∧ v.winner = .smith ∧
    v.coins .jones = w.coins .jones ∧
    v.coins .smith ≤ w.coins .smith + n ∧ w.coins .smith ≤ v.coins .smith + n)

theorem legal (n : Nat) : Admissible evidence (turns n) := by
  refine ⟨fun _ => .inl (.inl rfl),fun _ _ h => .inl (.inr h),?_⟩
  rintro w v (h|h)
  · exact (narrow_ok _).respects _ _ h
  exact h.1

theorem exact_result (n : Nat) :
    Knowledge evidence (turns n) actual reasoning ↔ n = 0 := by
  constructor
  · intro k
    by_cases eq : n = 0
    · exact eq
    exact False.elim (setup.falseGoal (k.2 miss
      (.inr ⟨rfl,rfl,rfl,by change 9 ≤ 10+n; omega,by change 10 ≤ 9+n;omega⟩)))
  rintro rfl
  refine ⟨case_i.jtb.1,?_⟩
  rintro v (h|⟨_,a,_,hi,lo⟩)
  · exact original_cases.1.1.2 v h
  unfold e
  rw [a]
  exact Nat.le_antisymm hi lo

def under (k : Nat) (w : World) := w.coins w.winner ≤ k

theorem weaken {k : Nat} (h : 10 ≤ k) : Entails d (under k) := by
  intro v p
  unfold under
  have z : v.coins v.winner = 10 := d_to_e v p
  rw [z]
  exact h

theorem coins_margin {k : Nat} (h : 10 ≤ k) (n : Nat) :
    Knowledge evidence (turns n) actual (start.infer (weaken h) takeStep) ↔ 10 + n ≤ k := by
  constructor
  · intro know
    exact know.2 (scenario .smith (10+n)) (.inr
      ⟨rfl,rfl,rfl,Nat.le_refl _,by change 10 ≤ 10 + n + n;omega⟩)
  intro cap
  refine ⟨start.closes _ _ setup.grounded _ _ trivial,?_⟩
  rintro v (near|⟨_,a,_,hi,_⟩)
  · have z : v.coins v.winner = 10 := original_cases.1.1.2 v near
    unfold under
    rw [z]
    exact h
  unfold under
  rw [a]
  exact Nat.le_trans hi cap

end Coins

namespace Talk

theorem upper_to_goal : Entails (enough 54) (enough 100) :=
  fun _ h => Nat.le_trans h (by decide)

def viaExact := (prior.infer (step (c := 54) (by decide)) (fun _ => True)).infer
    upper_to_goal (fun _ => True)
def rounded := (Route.start (W := Tally) (fun n : Nat => n = 53)).infer
    upper_to_goal (fun _ => True)

theorem mistaken_route (x y : Nat) :
    (Knowledge room (reach x y) actual viaExact ↔
      Knowledge room (reach x y) actual rounded) ∧
    (Knowledge room (reach x y) actual rounded ↔ 53 + x ≤ 100) ∧
    ¬ viaExact.TrueLemmas actual ∧ rounded.TrueLemmas actual := by
  have j : viaExact.JB room actual :=
    ⟨⟨⟨rfl,trivial⟩,trivial⟩,fun _ h => Eq.trans h.2 h.1⟩
  have k : rounded.JB room actual :=
    ⟨⟨rfl,trivial⟩,fun v h => step (by decide) v (Eq.trans h.2 h.1)⟩
  refine ⟨⟨fun z => ⟨k,z.2⟩,fun z => ⟨j,z.2⟩⟩,?_,
    fun h => (show 52 ≠ 53 by decide) h.2.1,
    ⟨by change 52 ≤ 54; decide,trivial⟩⟩
  rw [← margin (c := 100) (by decide) x y]
  exact ⟨fun z => ⟨(belief _).1.1,z.2⟩,fun z => ⟨k,z.2⟩⟩

theorem correct_count :
    let w : Tally := (53,53)
    (inference (c := 53) (by decide)).JTB room w ∧
    (inference (c := 53) (by decide)).TrueLemmas w ∧
    ¬ Knowledge room (reach 1 1) w (inference (c := 53) (by decide)) := by
  refine ⟨⟨⟨⟨rfl,trivial⟩,fun _ h => Eq.trans h.2 h.1⟩,Nat.le_refl _⟩,
    ⟨rfl,trivial⟩,?_⟩
  intro know
  exact (show ¬ 54 ≤ 53 by decide) (know.2 (53,54)
    (.inr ⟨rfl,Nat.le_refl _,by change 53 ≤ 54 + 1;decide⟩))

end Talk

namespace City
open Ford

def whereElse (possible : Ford.City → Prop) (w v : World) :=
  narrow evidence w v ∨ (evidence.Same w v ∧ possible v.brown)

theorem any_choice (possible : Ford.City → Prop) :
    Admissible evidence (whereElse possible) ∧
    (Knowledge evidence (whereElse possible) actual (reasoning .barcelona) ↔
      ∀ c, possible c → c = .barcelona) := by
  refine ⟨⟨fun _ => .inl (.inl rfl),fun _ _ h => .inl (.inr h),?_⟩,?_,?_⟩
  · rintro w v (h|h)
    · exact (narrow_ok _).respects _ _ h
    exact h.1
  · intro know c h
    exact (know.2 (rented c) (.inr ⟨rfl,h⟩)).resolve_left (no_ownership c)
  intro all
  refine ⟨case_ii.jtb.1,?_⟩
  rintro v (h|h)
  · exact original_cases.2.1.2 v h
  exact Or.inr (all _ h.2)

end City

namespace Talk

def interval (v : Tally) := 52 ≤ v.2 ∧ v.2 ≤ 54

theorem capacity_band (x y : Nat) :
    (Middle room actual exact53 (enough 54) interval ∧
      Box (reach x y) actual interval) ↔ x ≤ 1 ∧ y ≤ 1 := by
  constructor
  · rintro ⟨_,h⟩
    have hi : 53 + x ≤ 54 := (h (53,53+x) (.inr
      ⟨rfl,Nat.le_refl _,by change 53 ≤ 53+x+y; omega⟩)).2
    have lo : 52 ≤ 53-y := (h (53,53-y) (.inr
      ⟨rfl,by change 53-y ≤ 53+x; omega,by change 53 ≤ 53-y+y; omega⟩)).1
    omega
  rintro ⟨hx,hy⟩
  have yes : interval actual := by unfold interval actual; decide
  have app : Entails exact53 interval := by
    intro i e
    unfold interval
    rw [show i.2 = 53 from e]
    decide
  refine ⟨⟨app,fun _ h => h.2,yes,fun i h => app i (Eq.trans h.2 h.1),
    fun h => (show 52 ≠ 53 by decide) (h actual yes),
    fun h => (show ¬ 52 ≤ 51 by decide)
      (h (53,51) (show 51 ≤ 54 by decide)).1⟩,?_⟩
  rintro v (rfl|⟨_,a,b⟩)
  · exact yes
  change v.2 ≤ 53 + x at a
  change 53 ≤ v.2 + y at b
  unfold interval
  omega

theorem tacit (x y : Nat) :
    (Knowledge room (reach x y) actual
      (Route.start (p := enough 54) (fun n : Nat => n = 53)) ↔ x ≤ 1) ∧
    (Knowledge room (reach x y) actual rounded ↔ x ≤ 47) := by
  have j : (Route.start (p := enough 54) (fun n : Nat => n = 53)).JB room actual :=
    ⟨rfl,fun i h => step (by decide) i (Eq.trans h.2 h.1)⟩
  refine ⟨?_,?_⟩
  · have r := margin (c := 54) (by decide) x y
    constructor
    · intro k
      have := r.mp ⟨(belief _).1.1,k.2⟩
      omega
    intro h
    exact ⟨j,(r.mpr (by omega)).2⟩
  rw [(mistaken_route x y).2.1]
  omega

end Talk

theorem gettier :
    Job.reasoning.JTB Job.evidence Job.actual ∧ ¬ Job.reasoning.TrueLemmas Job.actual ∧
    (Ford.reasoning .barcelona).JTB Ford.evidence Ford.actual ∧
    ¬ (Ford.reasoning .barcelona).TrueLemmas Ford.actual ∧
    ¬ Knowledge Job.evidence Job.evidence.Same Job.actual Job.reasoning ∧
    ¬ Knowledge Ford.evidence Ford.evidence.Same Ford.actual (Ford.reasoning .barcelona) :=
  ⟨Job.case_i.jtb,Job.case_i.falseLemma,Ford.case_ii.jtb,Ford.case_ii.falseLemma,
    original_cases.1.2,original_cases.2.2⟩
end Exchange

end Philosophy.Arguments.Gettier
end
