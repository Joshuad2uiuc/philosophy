module

public import Philosophy.Arguments.Cogito.Recollection

@[expose] public section
namespace Philosophy.Arguments.Cogito

/- Is inspection of the particular enough to teach the major?
   Vary the possible bearer of "I", the time and the episode.
   An inspection rule specifies which first-person presentations call
   for an existence judgment. Its truth is kept separate from its scope. -/
namespace Instruction
open Cartesian Reasoning Memory
variable {s : Sorts}
abbrev Rule (s : Sorts) := Point s → Prop

def requires (q : Rule s) (d : Domain s) :=
  ∀ p, q p → Ego d p

def extent (q : Rule s) : Domain s :=
  fun w t x => ∃ e, q ⟨w,t,e,x⟩

theorem realizable (q : Rule s) : requires q (extent q) :=
  fun p h => ⟨p.token,h⟩

theorem flows (q r : Rule s) :
    (∀ d, requires q d → requires r d) ↔
    ∀ p, r p → ∃ e, q {p with token := e} := by
  constructor
  · exact fun h p hp => h _ (realizable q) p hp
  · intro all d ok p h
    obtain ⟨e,tag⟩ := all p h
    exact ok {p with token := e} tag

theorem corresponds (m : Scene s) (d : Domain s) :
    requires (Mine m Mental) d ↔ Grounded m Mental d :=
  ⟨fun h w t e x live attr => h ⟨w,t,e,x⟩ ⟨live,attr⟩,fun g _ h => token_existence g h⟩

def lesson (m : Scene s) (q : Rule s) :=
  ∀ d, requires q d → Grounded m Mental d

theorem teaches (m : Scene s) (q : Rule s) :
    lesson m q ↔ ∀ p, Mine m Mental p → ∃ e, q {p with token := e} := by
  simp only [lesson,← corresponds,flows]

/-- Success on the direct test can be vacuous if the intended
    generalization is assumed by every candidate from the start. -/
theorem preloaded (m : Scene s) (q : Rule s) :
    (∀ d, Grounded m Mental d → requires q d → Grounded m Mental d) ∧
    ((∀ d, Grounded m Mental d → (requires q d ↔ Grounded m Mental d)) ↔
       ∀ p, q p → Thinks m p.world p.time p.center) := by
  refine ⟨fun _ h _ => h,?_,?_⟩
  · intro h
    exact (h _ (least_is_grounded _ _)).mpr (least_is_grounded _ _)
  · intro only d g
    exact ⟨fun _ => g,fun _ p h => inference g (only p h)⟩

def restrict (q : Rule s) (keep : s.Token → Prop) : Rule s :=
  fun p => keep p.token ∧ q p

def robust (q r : Rule s) :=
  ∀ keep d, requires (restrict q keep) d → requires (restrict r keep) d

theorem test_one (q r : Rule s) :
    robust q r ↔ ∀ p, r p → q p := by
  constructor
  · intro h p hp
    let key := fun e => e = p.token
    obtain ⟨e,eq,ok⟩ := (flows _ _).mp (h key) p ⟨rfl,hp⟩
    change e = p.token at eq
    subst e
    exact ok
  · exact fun h _ _ g p use => g p ⟨use.1,h p use.2⟩

/-- Both directions refer to the same tests. The target is the explicitly
    chosen scope of attributed mental performances. -/
theorem exact_scope (q r : Rule s) :
    (∀ keep d, requires (restrict q keep) d ↔ requires (restrict r keep) d) ↔
      ∀ p, q p ↔ r p := by
  constructor
  · intro h p
    exact ⟨(test_one r q).mp (fun k d => (h k d).mpr) p,
      (test_one q r).mp (fun k d => (h k d).mp) p⟩
  · intro h k d
    exact ⟨(test_one _ _).mpr (fun p => (h p).mpr) k d,
      (test_one _ _).mpr (fun p => (h p).mp) k d⟩

/-- Restricting the evidence to one actual act, even if compelling
    in its own right, teaches the entire law only on this condition. -/
theorem one (m : Scene s) (a : Point s) :
    lesson m (fun p => p = a) ↔
    ∀ p, Mine m Mental p → p.world = a.world ∧ p.time = a.time ∧ p.center = a.center := by
  rw [teaches]
  constructor
  · intro h p live
    obtain ⟨e,rfl⟩ := h p live
    exact ⟨rfl,rfl,rfl⟩
  · intro h p live
    obtain ⟨w,t,x⟩ := h p live
    cases a
    cases p
    simp at w t x
    subst_vars
    exact ⟨_,rfl⟩

/-- Change just the interpretation of existence, not the actual scene.
    If the rule covers every thinking occasion, an admissible prior can
    still have far more alternatives than are needed for this test. -/
def options (m : Scene s) (p : Point s) (prior : Domain s → Prop) : Info s :=
  fun b => ∃ d, prior d ∧ b = ⟨m,d,p⟩

def grasp (q : Rule s) : Info s := fun b => requires q b.domain

theorem update (m : Scene s) (p : Point s) (q : Rule s)
    (prior : Domain s → Prop) (wide : prior (extent q)) :
    Fixes (learn (options m p prior) (grasp q)) ⟨m,extent q,p⟩ major ↔ lesson m q := by
  constructor
  · intro all
    have g := (inference_iff m (extent q)).mp (all.2 _ all.1)
    exact (teaches _ _).mpr (fun _ h => token_existence g h)
  · intro l
    refine ⟨⟨⟨_,wide,rfl⟩,realizable _⟩,?_⟩
    rintro _ ⟨⟨d,_,rfl⟩,ok⟩
    exact (inference_iff _ _).mpr (l d ok)
end Instruction

namespace Instruction
open Cartesian Reasoning Memory
variable {s : Sorts}

theorem learn_rule (m : Scene s) (p : Point s) (q : Rule s)
    (prior : Domain s → Prop) (wide : prior (extent q)) {a : Domain s}
    (actual : prior a) (ok : requires q a) :
    Fixes (learn (options m p prior) (grasp q)) ⟨m,a,p⟩ major ↔ lesson m q := by
  have real : learn (options m p prior) (grasp q) ⟨m,a,p⟩ := ⟨⟨_,actual,rfl⟩,ok⟩
  have alt : learn (options m p prior) (grasp q) ⟨m,extent q,p⟩ :=
    ⟨⟨_,wide,rfl⟩,realizable q⟩
  rw [← update m p q prior wide]
  exact ⟨fun h => ⟨alt,h.2⟩,fun h => ⟨real,h.2⟩⟩

/- Return to the example of apparent memory.
   At the later time I hear a recording and form a present judgment.
   The earlier entry may contain my earlier avowal or only its echo.
   The mere inscription bears my name in either case. -/
abbrev S : Sorts := ⟨Unit,Bool,Bool,Unit⟩
def episode (past judge : Bool) : Scene S :=
  { mode := fun _ t e =>
      if t then (if e then (if judge then .conceive else .idle) else .feel)
      else (if past && e then .avow else .echo)
    agent := fun _ _ _ _ => True
    bodily := fun _ _ _ => False }
def pt (t e : Bool) : Point S := ⟨(),t,e,()⟩
def attends (m : Scene S) := Mine m Reflective
def impressed (m : Scene S) := Mine m (fun a => Mental a ∨ a = .echo)
def now (past : Bool) : Case S :=
  ⟨episode past true,Thinks (episode past true),pt true true⟩

theorem nearest (past : Bool) :
    lesson (episode past true) (attends (episode past true)) ∧
    ¬robust (attends (episode past true)) (Mine (episode past true) Mental) ∧
    ¬lesson (episode past false) (attends (episode past false)) := by
  refine ⟨(teaches _ _).mpr ?_,?_,?_⟩
  · rintro ⟨⟨⟩,t,e,⟨⟩⟩ h
    cases t
    · cases past
      · simp [Mine, Live, episode, Mental, Reflective] at h
      · exact ⟨true,Or.inr rfl,True.intro⟩
    · exact ⟨true,Or.inl rfl,True.intro⟩
  · intro r
    have h := (test_one _ _).mp r (pt true false) ⟨Or.inr rfl,True.intro⟩
    rcases h.1 with a|a <;> cases a
  · intro h
    obtain ⟨e,k,_⟩ := (teaches _ _).mp h (pt true false) ⟨Or.inr rfl,True.intro⟩
    cases e <;> rcases k with a|a <;> cases a

theorem extra :
    lesson (episode false true) (impressed (episode false true)) ∧
    ¬requires (impressed (episode false true)) (Thinks (episode false true)) ∧
    requires (impressed (episode false true)) (fun _ _ _ => True) := by
  refine ⟨(teaches _ _).mpr (fun p a => ⟨p.token,Or.inl a.1,a.2⟩),?_,fun _ _ => True.intro⟩
  · intro h
    obtain ⟨e,u,_⟩ := h (pt false true) ⟨Or.inr rfl,True.intro⟩
    simp [episode,pt,Mental,Reflective] at u

theorem memory (past : Bool) :
    let b := now past
    major b ∧ own b ∧ present b ∧ singleAgent b ∧
    (existsAt false b ↔ past = true) ∧
    (earlierOwn false true b ↔ past = true) ∧
    ¬b.scene.bodily () true () := by
  refine ⟨fun _ _ _ h => h,⟨Or.inl rfl,True.intro⟩,⟨true,Or.inl (Or.inl rfl),True.intro⟩,
    fun _ _ _ => ⟨(),True.intro,fun y _ => Subsingleton.elim _ _⟩,?_,?_,fun h => h⟩
  · constructor
    · rintro ⟨e,k,_⟩
      cases past
      · simp [now,episode,pt,Mental,Reflective] at k
      · rfl
    · rintro rfl
      exact ⟨true,Or.inl (Or.inr rfl),True.intro⟩
  · cases past <;> simp [earlierOwn,now,episode,pt,Mine,Live,Reflective]

def witnesses (b : Case S) := b = now true ∨ b = now false

theorem remembered (test : Info S) (keep : test (now true)) (onlyHere : Local test) :
    let after := learn (learn witnesses own) test
    Fixes after (now true) present ∧
    ¬Fixes after (now true) (existsAt false) ∧
    ¬Fixes after (now true) (earlierOwn false true) := by
  have other : learn (learn witnesses own) test (now false) :=
    ⟨⟨.inr rfl,(memory false).2.1⟩,onlyHere (now true) (now false) rfl keep⟩
  refine ⟨⟨⟨⟨.inl rfl,(memory true).2.1⟩,keep⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨⟨(rfl|rfl),_⟩,_⟩
    · exact (memory true).2.2.1
    · exact (memory false).2.2.1
  · exact fun h => Bool.noConfusion ((memory false).2.2.2.2.1.mp (h.2 _ other))
  · exact fun h => Bool.noConfusion ((memory false).2.2.2.2.2.1.mp (h.2 _ other))

theorem single_judgment (past : Bool) :
    lesson (episode past true) (fun p => p = pt true true) ↔ past = false := by
  rw [one]
  constructor
  · intro h
    cases past
    · rfl
    · exact Bool.noConfusion (h (pt false true) ⟨Or.inl (Or.inr rfl),True.intro⟩).2.1
  · rintro rfl ⟨⟨⟩,t,e,⟨⟩⟩ h
    cases t
    · simp [Mine,Live,episode,Mental,Reflective] at h
    · exact ⟨rfl,rfl,rfl⟩
end Instruction

end Philosophy.Arguments.Cogito
