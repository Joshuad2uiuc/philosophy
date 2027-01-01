module

public import Philosophy.Arguments.Recognition.Reconstruction

/-!
# Hegel — Lordship and bondage

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Recognition

/-!
## Alternative premises

Does obedience under every withdrawal reveal how the worker would respond without force?
-/

namespace Alternatives
open Reconstruction Reconstruction.Person
variable {A : Type}

def release (s : Encounter A) : Encounter A := {s with forced := fun _ _ => False}

theorem control (s : Encounter A) (a b : A) (live : openTo s a b)
    (force : s.forced a b) (g : A → Prop) : response s b g a :=
  ⟨live, Or.inl force⟩

theorem release_test (s : Encounter A) (a b : A) :
    (actual s b a ∧ ¬ actual (release s) b a) ↔
      openTo s a b ∧ s.forced a b ∧ ¬ s.regards a b := by
  constructor
  · rintro ⟨⟨live, cause⟩, lost⟩
    have no : ¬ s.regards a b := fun yes =>
      lost ⟨live, Or.inr ⟨yes, id⟩⟩
    exact ⟨live, cause.elim id (fun yes => False.elim (no yes.1)), no⟩
  · rintro ⟨live, force, no⟩
    exact ⟨⟨live, Or.inl force⟩, fun h => h.2.elim id (fun k => no k.1)⟩

theorem independent_after (s : Encounter A) (a b : A) :
    (∃ P, respects (release s) b P ∧ matters (release s) b P (fun i => i = a)) ↔
    mutualStanding s a b := by
  rw [possible_confirmation]
  constructor
  · rintro ⟨i, rfl, m, _⟩
    exact m
  · exact fun m => ⟨a, rfl, m, id⟩

theorem two_workers :
    let yes := scene True True False
    let no := scene True False False
    (∀ g, response yes lord g = response no lord g) ∧
    response no lord (alone worker) worker ∧
    actual (release yes) lord worker ∧ ¬ actual (release no) lord worker ∧
    ¬ ∃ P, respects (release yes) lord P ∧ matters (release yes) lord P (alone worker) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    funext i
    cases i <;> simp [response, openTo, scene]
  · simp [response, openTo, scene]
  · simp [actual, response, openTo, release, scene]
  · simp [actual, response, openTo, release, scene]
  · exact fun h => (by simp [mutualStanding, scene] :
      ¬ mutualStanding (scene True True False) worker lord)
      ((independent_after _ _ _).mp h)

end Alternatives

/-!
## Boundary case

Can the lord depend on a worker’s service while being indifferent to the worker’s approval?
-/

namespace Boundary
open Reconstruction Reconstruction.Person

variable {A : Type}

-- The worker is still present but unable to supply this task.
def without (s : Encounter A) (b : A) (g : A → Prop) :=
  fun a => actual s b a ∧ ¬g a

def needs (s : Encounter A) (b : A) (P : Verdict A) (g : A → Prop) :=
  P (actual s b) ∧ ¬P (without s b g)

theorem removal (s : Encounter A) (b : A) (g : A → Prop) :
    (∃ P, respects s b P ∧ needs s b P g) ↔
    ∃ a, g a ∧ s.regards b a ∧ actual s b a := by
  constructor
  · rintro ⟨P,ok,h,no⟩
    apply Classical.byContradiction
    intro bad
    apply no
    apply (ok _ _ ?_).mp h
    exact fun a r => ⟨fun yes => ⟨yes,fun ga => bad ⟨a,ga,r,yes⟩⟩,And.left⟩
  · rintro ⟨a,ga,r,yes⟩
    exact ⟨consult a,fun _ _ h => h a r,yes,fun l => l.2 ga⟩

theorem only_force (s : Encounter A) (b : A) (g : A → Prop)
    (free : ∀ a, g a → ¬s.forced a b) (P : Verdict A) :
    needs s b P g ↔ matters s b P g := by
  have eq : without s b g = response s b g := by
    funext a
    apply propext
    unfold without actual response
    grind
  unfold needs matters
  rw [eq]

theorem work_without_regard :
    let s := scene True False False
    needs s lord (consult worker) (alone worker) ∧
    (∀ P, ¬matters s lord P (alone worker)) ∧
    ¬mutualStanding s worker lord := by
  refine ⟨?_,fun P => pressure_blocks _ _ P _ (by simp [alone,scene]),?_⟩
  · simp [needs,consult,without,alone,actual,response,openTo,scene]
  · simp [mutualStanding,scene]

theorem recognized_but_forced :
    let s := scene True False True
    (∃ P, respects s lord P ∧ needs s lord P (alone worker)) ∧
    ¬ ∃ P, respects s lord P ∧ matters s lord P (alone worker) := by
  simp only [removal,possible_confirmation]
  simp [alone,actual,response,openTo,scene,mutualStanding]

def labor : Encounter Person where
  alive _ := True
  regards _ _ := False
  forced a b := a ≠ lord ∧ b = lord

def both (a : Person) := a ≠ lord
def access (skills : Person → Bool → Prop) : Verdict Person :=
  fun u => ∀ job, (u worker ∧ skills worker job) ∨ (u witness ∧ skills witness job)

def distinct (a : Person) (j : Bool) :=
  (a = worker ∧ j = true) ∨ (a = witness ∧ j = false)
def versatile (a : Person) (_ : Bool) := a ≠ lord
def together (skills : Person → Bool → Prop) : Verdict Person :=
  fun u => u worker ∧ u witness ∧
    ((skills worker true ∧ skills witness false) ∨
     (skills worker false ∧ skills witness true))

theorem skill :
    actual labor lord worker ∧ actual labor lord witness ∧
    ¬access (fun _ j => j = true) (actual labor lord) ∧
    access distinct (actual labor lord) ∧
    ¬(∃ a, ∀ j, distinct a j) ∧
    needs labor lord (access distinct) (alone worker) ∧
    needs labor lord (access distinct) (alone witness) ∧
    (∀ P, ¬matters labor lord P both) := by
  have none : ¬(∃ a, ∀ j, distinct a j) := by
    rintro ⟨a,h⟩
    have x := h true
    have y := h false
    simp [distinct] at x y
    grind
  have still : ∀ P, ¬matters labor lord P both :=
    fun P => pressure_blocks _ _ P _ (fun _ h => ⟨h,rfl⟩)
  refine ⟨?_,?_,?_,?_,none,?_,?_,still⟩ <;> simp [needs,access,without,actual,response,openTo,labor,alone,Bool.forall_bool,distinct]

theorem backup :
    ¬needs labor lord (access versatile) (alone worker) ∧
    ¬needs labor lord (access versatile) (alone witness) ∧
    needs labor lord (access versatile) both ∧
    needs labor lord (together versatile) (alone worker) ∧
    together distinct (actual labor lord) := by
  simp [needs,access,without,actual,response,openTo,labor,alone,
    distinct,both,together,versatile]

theorem free_service :
    actual labor lord = actual council lord ∧
    respects council lord (access distinct) ∧
    matters council lord (access distinct) (alone worker) ∧
    ¬matters labor lord (access distinct) (alone worker) := by
  refine ⟨?_,?_,?_,pressure_blocks _ _ _ _ (by simp [alone,labor])⟩
  · funext i
    simp [labor,council,actual,response,openTo]
  · intro u v agree
    have w := agree worker (by simp [council])
    have t := agree witness (by simp [council])
    simp [access,w,t]
  · simp [matters,council,alone,access,distinct,actual,response,openTo,Bool.forall_bool]

end Boundary

/-!
## Related arguments

Can the lord acknowledge the worker by letting the worker decide what to make?
-/

namespace Exchange
open Reconstruction Reconstruction.Person

-- A unit of present enjoyment, assurance of another effortless delivery,
-- the power of command, and the success of the worker's independent project.
structure Outcome where
  now : Nat
  ready : Nat
  power : Nat
  project : Nat

structure Values where
  later : Nat
  mastery : Nat
  care : Nat

def score (v : Values) (s : Outcome) :=
  s.now + s.ready * v.later + s.power * v.mastery + s.project * v.care

def prefer (v : Values) (s t : Outcome) := score v t < score v s

def lordshipNow : Outcome := ⟨1,1,1,0⟩
def ownLabor : Outcome := ⟨1,0,0,0⟩
def equalSupply : Outcome := ⟨1,1,0,0⟩
def partner : Outcome := ⟨1,1,0,1⟩

theorem same_wine (v : Values) :
    prefer v lordshipNow ownLabor ↔ 0 < v.later ∨ 0 < v.mastery := by
  simp [prefer, score, lordshipNow, ownLabor]; omega

theorem ready_only :
    let v : Values := ⟨1,0,0⟩
    prefer v lordshipNow ownLabor ∧ ¬prefer v lordshipNow equalSupply ∧
    score v lordshipNow = score v partner := by
  unfold prefer; decide

theorem matched (v : Values) :
    (prefer v lordshipNow equalSupply ↔ 0 < v.mastery) ∧
    (prefer v partner equalSupply ↔ 0 < v.care) ∧
    (prefer v lordshipNow partner ↔ v.care < v.mastery) := by
  simp [prefer, score, lordshipNow, equalSupply, partner]

theorem disputed :
    let pure : Values := ⟨1,2,0⟩
    let mixed : Values := ⟨1,2,1⟩
    prefer pure lordshipNow partner ∧ prefer mixed lordshipNow partner ∧
    ¬prefer pure partner equalSupply ∧ prefer mixed partner equalSupply := by
  simp only [(matched _).2.2, (matched _).2.1]
  decide

-- One unit of present enjoyment can be given up for a worker's project.
def grant (benefit : Nat) : Outcome := ⟨0,benefit,1,1⟩
def withhold : Outcome := ⟨1,0,1,0⟩

theorem costly (v : Values) :
    (prefer v (grant 0) withhold ↔ 1 < v.care) ∧
    (prefer v (grant 1) withhold ↔ 1 < v.later + v.care) := by
  simp [prefer, score, grant, withhold]; omega

theorem instrumental_favor :
    let v : Values := ⟨2,2,0⟩
    prefer v lordshipNow partner ∧ prefer v (grant 1) withhold ∧
      ¬prefer v (grant 0) withhold := by
  unfold prefer; decide

-- A worker may nominate either task or decline both. An override imposes
-- task false on refusal. A grant honors the nomination at the stated cost.
structure Terms where
  values : Values
  returnToLord : Nat
  override : Prop
  enforce : Prop
  workerAssent : Prop
  standing : Prop

def honors (t : Terms) := prefer t.values (grant t.returnToLord) withhold

noncomputable def order (t : Terms) : Option Bool → Option Bool := by
  classical
  exact fun request => match request with
    | some j => if honors t then some j else some false
    | none => if t.override then some false else none

def delegates (t : Terms) := ∀ j, order t (some j) = some j
def refusal (t : Terms) := order t none = none
def setting (t : Terms) := scene (t.override ∧ t.enforce) t.workerAssent t.standing

def gets (t : Terms) := actual (setting t) lord worker
def independent (t : Terms) :=
  ∃ P, respects (setting t) lord P ∧ matters (setting t) lord P (alone worker)

theorem alternatives (t : Terms) :
    (delegates t ↔ honors t) ∧ (refusal t ↔ ¬t.override) := by
  classical
  by_cases h : honors t <;> simp [delegates, refusal, order, h]

theorem command (t : Terms) :
    gets t ↔ (t.override ∧ t.enforce) ∨ t.workerAssent := by
  simp [gets, setting, actual, response, scene, openTo]

theorem source (t : Terms) :
    independent t ↔ t.workerAssent ∧ t.standing ∧ ¬(t.override ∧ t.enforce) := by
  unfold independent
  rw [possible_confirmation]
  simp [alone, setting, mutualStanding, openTo, scene, and_assoc]

-- A submitted request includes consent. Once assent is withdrawn,
-- no task is nominated. Orders can go unfulfilled on refusal.
noncomputable def request (t : Terms) (j : Bool) (withdraw : Prop) : Option Bool := by
  classical
  exact if t.workerAssent ∧ ¬withdraw then some j else none

noncomputable def result (t : Terms) (j : Bool) (withdraw : Prop) : Option Bool := by
  classical
  exact match request t j withdraw with
    | some k => order t (some k)
    | none => if t.enforce then order t none else none

theorem bridge (t : Terms) (j : Bool) (g : Person → Prop) :
    result t j (g worker) ≠ none ↔ response (setting t) lord g worker := by
  classical
  by_cases work : t.workerAssent ∧ ¬g worker
  · by_cases h : honors t <;> simp [result, request, work, order, h, response, setting,
      scene, openTo]
  by_cases check : t.enforce <;> simp [result, request, order, work, response, setting,
    scene, openTo, check]

theorem change (t : Terms) (j : Bool) :
    result t j False ≠ none ∧ result t j True = none ↔
    t.workerAssent ∧ (refusal t ∨ ¬t.enforce) := by
  have before := bridge t j (fun _ => False)
  have later := bridge t j (fun _ => True)
  change result t j True ≠ none ↔ _ at later
  have back := not_congr later
  simp only [ne_eq, Classical.not_not] at back
  rw [before, back, (alternatives t).2]
  simp [response, setting, scene, openTo]
  grind

theorem confirmation (t : Terms) (j : Bool) :
    independent t ↔ t.standing ∧ result t j False ≠ none ∧ result t j True = none := by
  rw [source,change,(alternatives t).2]
  grind

def dictate : Terms := ⟨⟨0,3,2⟩,0,True,True,True,False⟩
def released : Terms := {dictate with override := False}
def peers : Terms := {released with standing := True}

theorem compelled_choice :
    delegates dictate ∧ ¬refusal dictate ∧ gets dictate ∧
    (∀ j, result dictate j False = some j ∧ result dictate j True = some false) ∧
    ¬independent dictate := by
  have cost : honors dictate := by unfold honors prefer; decide
  refine ⟨(alternatives _).1.mpr cost,fun h => (alternatives _).2.mp h trivial,
    (command _).mpr (.inr trivial),?_,?_⟩
  · simp [result, request, order, dictate, honors, prefer, score, grant, withhold]
  simp [source, dictate]

theorem private_choice :
    delegates released ∧ refusal released ∧ gets released ∧
    ¬independent released ∧ independent peers ∧
    (∀ j w, result released j w = result peers j w) ∧
    ¬independent {peers with workerAssent := False} := by
  refine ⟨(alternatives released).1.mpr ?_,(alternatives released).2.mpr id,
    (command released).mpr (.inr trivial),?_,?_,?_,?_⟩
  · unfold honors prefer; decide
  · simp [source,released,dictate]
  · simp [source,peers,released,dictate]
  · intro j w
    by_cases h : w <;> simp [result, order, request, h, honors, peers, released, dictate, prefer, score, grant, withhold]
  simp [source]

def threat : Terms := {dictate with standing := True}
def hollow : Terms := {threat with enforce := False}

theorem walk_away :
    (∀ x, order hollow x = order threat x) ∧
    ¬refusal hollow ∧ gets hollow ∧ gets threat ∧ independent hollow ∧ ¬independent threat ∧
    (∀ j, result hollow j True = none ∧ result threat j True ≠ none) ∧
    ¬gets {hollow with workerAssent := False} := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    cases x <;> simp [order, hollow, threat, dictate, honors, prefer, score, grant, withhold]
  all_goals simp [refusal, command, source, result, request, order, hollow, threat, dictate]

def permitsTie (t : Terms) :=
  score t.values withhold ≤ score t.values (grant t.returnToLord)
noncomputable def permissive (t : Terms) (j : Bool) : Bool := by
  classical
  exact if permitsTie t then j else false

theorem equal_cost :
    let t : Terms := {peers with values := ⟨0,3,1⟩}
    score t.values withhold = score t.values (grant 0) ∧
    order t (some true) = some false ∧ (∀ j, permissive t j = j) ∧
    independent t := by
  simp [order,honors,prefer,score,grant,withhold,permissive,permitsTie,source,
    peers,released,dictate]

inductive Object where
  | cup (n : Nat)
  | office
  | friend
open Object

-- Whether exercising successful control is itself an enduring delight
-- remains a premise. The same terms are assumed for each round.
def enjoyed (t : Terms) (p : Prop) : Object → Nat → Prop
  | cup n, day => n = day ∧ gets t
  | office, _ => p ∧ t.override ∧ t.enforce ∧ gets t
  | friend, _ => t.standing ∧ t.workerAssent ∧ ¬(t.override ∧ t.enforce)

def renewed (t : Terms) (p : Prop) := ∀ n, ∃ x, enjoyed t p x n
def lasting (t : Terms) (p : Prop) := ∃ x, ∀ n, enjoyed t p x n

theorem daily (t : Terms) (p : Prop) : renewed t p ↔ gets t := by
  constructor
  · intro h
    obtain ⟨thing, hg⟩ := h 0
    cases thing with
    | cup n => exact hg.2
    | office => exact hg.2.2.2
    | friend => exact (command t).mpr (.inr hg.2.1)
  exact fun yes n => ⟨cup n, rfl, yes⟩

theorem continued (t : Terms) (p : Prop) :
    lasting t p ↔ (p ∧ t.override ∧ t.enforce) ∨ independent t := by
  rw [source]
  constructor
  · rintro ⟨thing, all⟩
    cases thing with
    | cup n =>
      have h : n = n+1 := (all (n+1)).1
      omega
    | office => exact .inl ⟨(all 0).1,(all 0).2.1,(all 0).2.2.1⟩
    | friend => exact .inr ⟨(all 0).2.1,(all 0).1,(all 0).2.2⟩
  rintro (⟨hp,hf,he⟩|⟨hw,hm,hf⟩)
  · exact ⟨office, fun _ => ⟨hp,hf,he,(command t).mpr (.inl ⟨hf,he⟩)⟩⟩
  exact ⟨friend, fun _ => ⟨hm,hw,hf⟩⟩

def master : Terms := {dictate with workerAssent := False, values := ⟨0,3,0⟩}

theorem fresh_cups :
    prefer master.values lordshipNow partner ∧ gets master ∧
    ¬master.workerAssent ∧ ¬independent master ∧ renewed master False ∧
    ¬lasting master False ∧ lasting master True ∧
    gets peers ∧ independent peers ∧ lasting peers False := by
  simp [continued, daily, source, command, master, peers, released, dictate,
    prefer, score, lordshipNow, partner]

end Exchange

end Philosophy.Arguments.Recognition
end
