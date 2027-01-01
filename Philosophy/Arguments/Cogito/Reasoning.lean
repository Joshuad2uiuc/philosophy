module

public import Philosophy.Arguments.Cogito.Descartes

@[expose] public section
namespace Philosophy.Arguments.Cogito

/-!
This experiment reuses the original semantics of attributed acts. An alternative
now varies the scene and existence interpretation too. An external statement
about all alternatives is distinct from a trace of reasoning. Here we can
test whether a premise is *needed*, not whether someone actually used it.
-/
namespace Reasoning
open Cartesian

variable {s : Sorts}

structure Case (s : Sorts) where
  scene : Scene s
  domain : Domain s
  point : Point s

abbrev Info (s : Sorts) := Case s → Prop

def Fixes (i : Info s) (a : Case s) (q : Info s) : Prop :=
  i a ∧ ∀ b, i b → q b

def learn (i evidence : Info s) : Info s := fun b => i b ∧ evidence b

def major (b : Case s) : Prop :=
  ∀ w t x, Thinks b.scene w t x → b.domain w t x

def present (b : Case s) := Ego b.domain b.point

def own (b : Case s) := Mine b.scene Reflective b.point

def performsSafely (b : Case s) := UniformPerformance b.scene b.domain

def thinking (b : Case s) :=
  Thinks b.scene b.point.world b.point.time b.point.center

theorem own_thinks {b : Case s} (h : own b) : thinking b :=
  ⟨b.point.token, Or.inl h.1, h.2⟩

/- The syllogistic route works if its major is already available.
The observation here is first-person thought, including unreflective thought. -/
theorem syllogism {i : Info s} {a : Case s} (law : Fixes i a major)
    (minor : thinking a) : Fixes (learn i thinking) a present :=
  ⟨⟨law.1,minor⟩, fun b hb => law.2 b hb.1 _ _ _ hb.2⟩

/- Restrict attention to a live first-person performance.
We still require a semantic condition connecting acts to existence. -/
theorem direct {i : Info s} {a : Case s} (prior : i a) (act : own a)
    (safe : ∀ b, i b → performsSafely b) : Fixes (learn i own) a present :=
  ⟨⟨prior,act⟩, fun b hb =>
    token_existence ((performance_iff b.scene b.domain).mp (safe b hb.1)) hb.2⟩

/-- What the local update adds to the stock of information. The first
condition is sufficient for a prior possibility with a nonexisting center.
The second supplies a counterexample to the major *even after* the update. -/
theorem separation {i : Info s} {a : Case s} (prior : i a) (act : own a)
    (safe : ∀ b, i b → performsSafely b)
    (absent : ∃ b, i b ∧ ¬ present b)
    (residual : ∃ b, i b ∧ own b ∧ ¬ major b) :
    ¬ Fixes i a present ∧ Fixes (learn i own) a present ∧
    ¬ Fixes i a major ∧ ¬ Fixes (learn i own) a major := by
  obtain ⟨b,ib,neg⟩ := absent
  obtain ⟨c,ic,hc,nc⟩ := residual
  exact ⟨fun h => neg (h.2 b ib), direct prior act safe,
    fun h => nc (h.2 c ic), fun h => nc (h.2 c ⟨ic,hc⟩)⟩

/- Which alternative must attention exclude to *learn* the
major? The test works for every extra observation, without assuming its
reliability. Retaining the actual case is an explicit requirement. -/
theorem learn_major_iff (i extra : Info s) (a : Case s)
    (live : i a) (mine : own a) (kept : extra a) :
    Fixes (learn (learn i own) extra) a major ↔
    ∀ b, i b → own b → ¬ major b → ¬ extra b := by
  constructor
  · exact fun h b ib ob bad hit => bad (h.2 b ⟨⟨ib,ob⟩,hit⟩)
  · intro blocks
    exact ⟨⟨⟨live,mine⟩,kept⟩,fun b hb =>
      Classical.byContradiction fun bad => blocks b hb.1.1 hb.1.2 bad hb.2⟩

/- The admissible observations can depend on the whole local mode,
attribution map and current center. No condition on abstract truth
predicates or a global thinker rule appears among these observations. -/
def Visible {s : Sorts} (b : Case s) :=
  (b.scene.mode b.point.world b.point.time b.point.token,
   b.scene.agent b.point.world b.point.time b.point.token, b.point.center)

def Local (e : Info s) :=
  ∀ b c, Visible b = Visible c → e b → e c

section checks
open Cartesian.Tests

def awake : Case sig := ⟨scene,domain,actual⟩
def playback : Case sig := ⟨scene,domain,echo⟩
def rival : Case sig := ⟨split,domain,actual⟩
def openPrior : Info sig := fun b => b = awake ∨ b = playback ∨ b = rival
def strongPrior : Info sig := fun b => b = awake ∨ b = playback

theorem open_safe (b : Case sig) (hb : openPrior b) : performsSafely b := by
  rcases hb with rfl | rfl | rfl
  · exact (performance_iff scene domain).mpr reflective
  · exact (performance_iff scene domain).mpr reflective
  · exact performance_weaker.1

theorem awake_law : major awake := (inference_iff _ _).mpr mental_grounded
theorem replay_absent : ¬ present playback := fun h => h.2.1 rfl

/-- The actual reading validates the universal rule. Its availability is a
separate issue. The rival alternative misattributes a sensation to someone
outside the existence domain. It is a stress test of a weaker semantics. -/
theorem prior_gap :
    major awake ∧ ¬ Fixes openPrior awake present ∧
    Fixes (learn openPrior own) awake present ∧
    ¬ Fixes openPrior awake major ∧ ¬ Fixes (learn openPrior own) awake major :=
  ⟨awake_law, separation (i:=openPrior) (a:=awake) (Or.inl rfl) awake_act.1 open_safe
    ⟨playback, Or.inr (Or.inl rfl), replay_absent⟩
    ⟨rival, Or.inr (Or.inr rfl), performance_weaker.2.1.1,
      performance_weaker.2.2.2⟩⟩

/-- Even adding arbitrary local information true in the actual performance
cannot recover the major in this prior. The missing ingredient concerns
unobserved acts. -/
theorem local_limit (extra : Info sig) (locality : Local extra) (kept : extra awake) :
    ¬ Fixes (learn (learn openPrior own) extra) awake major := by
  intro h
  apply (learn_major_iff openPrior extra awake (Or.inl rfl) awake_act.1 kept).mp h
    rival (Or.inr (Or.inr rfl)) performance_weaker.2.1.1 performance_weaker.2.2.2
  exact locality awake rival rfl kept

/-- The stricter reading excludes the rival. The universal is available
even before the act, while the existential conclusion is still open.
The direct route also succeeds when we relax this prior to openPrior. -/
theorem prior_availability :
    Fixes strongPrior awake major ∧ ¬ Fixes strongPrior awake present ∧
    Fixes (learn strongPrior thinking) awake present ∧
    Fixes (learn strongPrior own) awake present := by
  have law : Fixes strongPrior awake major := by
    refine ⟨Or.inl rfl,?_⟩
    intro b hb
    rcases hb with rfl | rfl <;> exact awake_law
  exact ⟨law,fun h => replay_absent (h.2 playback (Or.inr rfl)),
    syllogism law (own_thinks (b:=awake) awake_act.1),
    direct law.1 awake_act.1 (fun b hb => inference_supports_performance (law.2 b hb))⟩

/-- Ownership without any existence bridge fails, even though the event
and first-person observation are identical to the successful case. -/
theorem lost_bridge :
    ∃ b : Case sig, own b ∧ Visible awake = Visible b ∧ ¬ present b :=
  ⟨⟨scene,nobody,actual⟩,awake_act.1,rfl,fun h => h⟩
end checks
open Cartesian.Tests

/- Hold implicit availability fixed. Give the reasoner a premise
ledger. Its representation is intentionally small. The only optional
entry is prior explicit assent to the general principle. A trace is a
normative reconstruction of a reason, never a psychological report. -/
inductive Trace where | attend | applyMajor

def Trace.citesMajor : Trace → Bool
  | .attend => false
  | .applyMajor => true

/-- The tacit stock must support the major. The explicit ledger can
mention it, but it can never overrule the tacit stock. The attention
route has to stand even on a specified weaker background. -/
def Allowed (i background : Info s) (a : Case s) (entered : Bool) (trace : Trace) :=
  Fixes i a major ∧ own a ∧
  (trace.citesMajor = true → entered = true) ∧
  match trace with
  | .attend => (∀ b, i b → background b) ∧ (∀ b, background b → performsSafely b)
  | .applyMajor => True

theorem route_sound {i background : Info s} {a : Case s} {entered : Bool} {trace : Trace}
    (ok : Allowed i background a entered trace) :
    Fixes (learn i own) a present := by
  obtain ⟨law,act,_,route⟩ := ok
  cases trace with
  | attend =>
    exact direct law.1 act (fun b ib => route.2 b (route.1 b ib))
  | applyMajor =>
    refine ⟨⟨law.1,act⟩,?_⟩
    exact fun b hb => law.2 b hb.1 _ _ _ (own_thinks hb.2)

theorem ledger_test (entered : Bool) :
    Allowed strongPrior openPrior awake entered .attend ∧
    (Allowed strongPrior openPrior awake entered .applyMajor ↔ entered = true) ∧
    ¬ Fixes strongPrior awake present ∧ ¬ Fixes openPrior awake major ∧
    Fixes (learn strongPrior own) awake present := by
  have safe : Allowed strongPrior openPrior awake entered .attend := by
    refine ⟨prior_availability.1,awake_act.1,(fun h => by cases h),?_,open_safe⟩
    intro b hb
    rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  refine ⟨safe,?_,prior_availability.2.1,prior_gap.2.2.2.1,route_sound safe⟩
  exact ⟨fun h => h.2.2.1 rfl,
    fun e => ⟨prior_availability.1,awake_act.1,fun _ => e,True.intro⟩⟩

/- Separate the act of remembering from its target. A grounded
attribution in the past gives past existence. A present representation
of that attribution has no automatic truth condition about the past. -/
def earlierOwn (t : s.Time) (e : s.Token) (b : Case s) : Prop :=
  Mine b.scene Reflective {b.point with time := t, token := e}

def existsAt (t : s.Time) (b : Case s) : Prop :=
  b.domain b.point.world t b.point.center

theorem genuine_past (b : Case s) (t : s.Time) (e : s.Token)
    (g : performsSafely b) (attributed : earlierOwn t e b) : existsAt t b :=
  token_existence ((performance_iff _ _).mp g) attributed

/-- Two times, one center and one token label per time. Time false is
earlier. Time true is later. The current mode is a conception whose
represented content is "I thought earlier". Setting the same content
in both records imposes no factivity assumption. -/
abbrev PairSig : Sorts := ⟨Unit,Bool,Unit,Unit⟩

def timeline (active : Bool → Bool) : Scene PairSig where
  mode := fun _ t _ => if active t then .conceive else .idle
  agent := fun _ _ _ _ => True
  bodily := fun _ _ _ => False

def atTime (active : Bool → Bool) (now : Bool) : Case PairSig :=
  ⟨timeline active,Generated (timeline active) Mental,⟨(),now,(),()⟩⟩

theorem all_grounded (active : Bool → Bool) (now : Bool) : major (atTime active now) :=
  fun _ _ _ h => h

theorem time_exists (active : Bool → Bool) (now t : Bool) :
    existsAt t (atTime active now) ↔ active t = true := by
  constructor
  · rintro ⟨_,h,_⟩
    cases v : active t with
    | true => rfl
    | false =>
      change Mental (if active t then .conceive else .idle) at h
      rw [v] at h
      exact (not_idle h).elim
  · intro h
    refine ⟨(),Or.inl (Or.inl ?_),True.intro⟩
    change (if active t then Mode.conceive else Mode.idle) = _
    rw [h]
    rfl

def memoryCase (past : Bool) := atTime (fun t => t || past) true
def memoryContent (_ : Case PairSig) : Info PairSig := earlierOwn false ()

theorem memory_contrast :
    Visible (memoryCase true) = Visible (memoryCase false) ∧
    memoryContent (memoryCase true) = memoryContent (memoryCase false) ∧
    (∀ past, major (memoryCase past) ∧ own (memoryCase past) ∧ present (memoryCase past)) ∧
    earlierOwn false () (memoryCase true) ∧ existsAt false (memoryCase true) ∧
    ¬ earlierOwn false () (memoryCase false) ∧ ¬ existsAt false (memoryCase false) := by
  have gone : ¬ existsAt false (memoryCase false) := fun h =>
    Bool.noConfusion ((time_exists _ _ _).mp h)
  refine ⟨rfl,rfl,?_,⟨Or.inl rfl,True.intro⟩,(time_exists _ _ _).mpr rfl,?_,gone⟩
  · intro past
    exact ⟨all_grounded _ _,⟨Or.inl rfl,True.intro⟩,(time_exists _ _ _).mpr rfl⟩
  · exact fun h => gone (genuine_past _ _ _ (inference_supports_performance
      (all_grounded _ _)) h)

/-- Symmetric check in the future. Continuous presence and cessation agree
on the entire current observation. A later report is not a premise here. -/
def continuation (future : Bool) := atTime (fun t => !t || future) false

theorem future_contrast :
    Visible (continuation true) = Visible (continuation false) ∧
    (∀ future, major (continuation future) ∧ own (continuation future) ∧
      present (continuation future) ∧ (existsAt true (continuation future) ↔ future = true)) := by
  refine ⟨rfl,?_⟩
  intro future
  exact ⟨all_grounded _ _,⟨Or.inl rfl,True.intro⟩,(time_exists _ _ _).mpr rfl,
    (time_exists _ _ _).trans (by simp)⟩

/-- Even a true current recollection report, understood as identifying
what is now represented, does not establish its truth. For any test of
the presented token data, retaining the veridical case also retains
a counterpart in which the past event failed to occur. -/
theorem memory_limit (test : Info PairSig) (loc : Local test)
    (hit : test (memoryCase true)) :
    ∃ b, test b ∧ own b ∧ major b ∧ present b ∧ ¬ memoryContent b b ∧
      ¬ existsAt false b := by
  obtain ⟨vis,_,both,_,_,miss,absent⟩ := memory_contrast
  exact ⟨memoryCase false,loc _ _ vis hit,(both false).2.1,(both false).1,
    (both false).2.2,miss,absent⟩

/-- Auxiliary test. The represented action is walking in both cases.
Only physical occurrence varies, keeping the subject embodied.
An ordinary walk requires a body in this reconstruction. -/
structure WalkRecord where
  episode : Case sig
  walks : Prop
  physical : walks →
    TrueAt episode.scene episode.domain episode.point (.embodied .self)

def walkingRecord (walks : Prop) : WalkRecord :=
  ⟨⟨scene,domain,plausible⟩,walks,fun _ => ⟨no_persistence.1,rfl,rfl,rfl⟩⟩

theorem walking_contrast :
    (walkingRecord True).episode = (walkingRecord False).episode ∧
    (∀ w, major (walkingRecord w).episode ∧ own (walkingRecord w).episode ∧
      present (walkingRecord w).episode) ∧
    (walkingRecord True).walks ∧ ¬ (walkingRecord False).walks :=
  ⟨rfl,fun _ => ⟨awake_law,⟨Or.inl rfl,rfl⟩,no_persistence.1⟩,True.intro,id⟩

/-- Stronger temporal test after review. Keep even the later acts fixed.
Both histories are silent later. Existence alone differs then. -/
def silent (survives : Bool) : Case PairSig :=
  ⟨timeline (fun t => !t), fun _ t _ => t = false ∨ survives = true,
    ⟨(),false,(),()⟩⟩

theorem silent_contrast :
    (silent true).scene = (silent false).scene ∧
    (∀ survives, major (silent survives) ∧ own (silent survives) ∧
      present (silent survives) ∧
      (∀ x, ¬ Thinks (silent survives).scene () true x) ∧
      (existsAt true (silent survives) ↔ survives = true)) := by
  refine ⟨rfl,?_⟩
  intro survives
  refine ⟨?_,⟨Or.inl rfl,True.intro⟩,Or.inl rfl,?_,?_⟩
  · rintro w t x ⟨_,busy,_⟩
    cases t with
    | false => exact Or.inl rfl
    | true => exact (not_idle busy).elim
  · rintro x ⟨_,busy,_⟩
    exact not_idle busy
  · exact ⟨fun h => h.elim (fun e => by cases e) id,Or.inr⟩

/- Treat the designated center as a mind. The converse applies
to that mind over the times represented, never to all existing things.
The modeled mental modes need to cover all occurrent thought to read
absence of these modes as genuine cessation. Forgetting is not cessation. -/
def mindAlwaysThinks (b : Case s) : Prop :=
  ∀ t, existsAt t b → Thinks b.scene b.point.world t b.point.center

theorem thought_at_iff {b : Case s} (law : major b) (mind : mindAlwaysThinks b)
    (t : s.Time) :
    Thinks b.scene b.point.world t b.point.center ↔ existsAt t b :=
  ⟨law _ _ _,mind t⟩

/-- The earlier silent survivor is inadmissible under the new condition. -/
theorem silent_revision (survives : Bool) :
    mindAlwaysThinks (silent survives) ↔ survives = false := by
  constructor
  · intro mind
    cases survives with
    | false => rfl
    | true =>
      have no := (silent_contrast.2 true).2.2.2.1 ()
      exact (no (mind true (Or.inr rfl))).elim
  · rintro rfl t h
    cases t with
    | false => exact ⟨(), Or.inl (Or.inl rfl), True.intro⟩
    | true => rcases h with h | h <;> cases h

/-- Neither persistence nor cessation follows from the current act alone.
The open branches now differ on both future thought and future existence. -/
theorem survival_still_open :
    Visible (continuation true) = Visible (continuation false) ∧
    (∀ future, major (continuation future) ∧ mindAlwaysThinks (continuation future) ∧
      own (continuation future) ∧ present (continuation future) ∧
      (existsAt true (continuation future) ↔ future = true) ∧
      (Thinks (continuation future).scene () true () ↔ future = true)) := by
  refine ⟨future_contrast.1,?_⟩
  intro future
  obtain ⟨law,mine,now,later⟩ := future_contrast.2 future
  have mind : mindAlwaysThinks (continuation future) := fun _ h => h
  exact ⟨law,mind,mine,now,later,(thought_at_iff law mind true).trans later⟩

end Reasoning

end Philosophy.Arguments.Cogito
