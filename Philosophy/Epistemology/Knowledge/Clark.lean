module

public import Philosophy.Epistemology.Knowledge.Gettier

/-!
# Michael Clark on how far back to check a belief's grounds

Clark's [*Knowledge and Grounds*](https://fenix.letras.ulisboa.pt/downloadFile/281582350893384/M.%20Clark%2C%20Knowledge%20and%20grounds.pdf#page=2)
(1963), reprint pp. 447–448, tests the
truth of an immediate ground, then the truth of each link used to accept it.
We represent one finite chain at a time. Its entries are claims in the
order in which one encounters them by asking why. The chain is supplied
as the basis actually used. Truth alone cannot identify that basis.

A deduction contributes its prior conclusions to the chain. Clark's own
testimony examples need a different treatment since past ownership can
justify a belief in present ownership without entailing it.
-/

@[expose] public section
namespace Philosophy.Epistemology.Knowledge.Clark

open Philosophy.Arguments.Gettier.Reconstruction

structure Chain where
  immediate : Prop
  deeper : List Prop

def Chain.Full (c : Chain) : Prop := c.immediate ∧ ∀ p ∈ c.deeper, p

def Immediate (b : Gettier.Belief) (c : Chain) : Prop := b.JTB ∧ c.immediate

def Revised (b : Gettier.Belief) (c : Chain) : Prop := b.JTB ∧ c.Full

theorem revised_iff (b : Gettier.Belief) (c : Chain) :
    Revised b c ↔ Immediate b c ∧ ∀ p ∈ c.deeper, p :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section Deduction

variable {W O : Type} {p q : Claim W}

/-- Each inference adds the claim from which it proceeds. A starting
belief contributes no *earlier* claim. -/
def earlier (w : W) : {p : Claim W} → Route W O p → List Prop
  | _, .start _ => []
  | _, @Route.infer _ _ prior _ d _ _ => prior w :: earlier w d

theorem earlier_iff (w : W) (d : Route W O p) :
    (∀ r ∈ earlier w d, r) ↔ d.TrueLemmas w := by
  induction d with
  | start _ => simp [earlier, Route.TrueLemmas]
  | infer d _ _ ih =>
    rw [earlier, Route.TrueLemmas, List.forall_mem_cons, ih]

/-- When Smith reasons from p to q, the last premise is p. Earlier
premises are recovered from the route to p. The result q stays separate. -/
def grounds (w : W) (d : Route W O p) : Chain := ⟨p w, earlier w d⟩

theorem grounds_iff (w : W) (d : Route W O p) (step : Entails p q) (take : O → Prop) :
    (grounds w d).Full ↔ (d.infer step take).TrueLemmas w :=
  and_congr_right fun _ => earlier_iff w d

/-- The old tests on an adopted deduction are recovered jointly.
Belief and warrant still come from the original evidence model. -/
theorem revised_infer_iff (m : Evidence W O) (w : W) (d : Route W O p)
    (step : Entails p q) (take : O → Prop) :
    Revised (Gettier.fromRoute m w (d.infer step take)) (grounds w d) ↔
      (d.infer step take).JTB m w ∧ (d.infer step take).TrueLemmas w :=
  and_congr (Gettier.from_route_iff ..) (grounds_iff w d step take)

/-- Once Smith justifiably accepts the premise and actually takes the
step, full grounds already give the truth of the conclusion by entailment. -/
theorem adopted_iff {m : Evidence W O} {w : W} {d : Route W O p}
    (prior : d.JB m w) (step : Entails p q) {take : O → Prop}
    (drawn : take (m.signal w)) :
    Revised (Gettier.fromRoute m w (d.infer step take)) (grounds w d) ↔
      (d.infer step take).TrueLemmas w := by
  rw [revised_infer_iff]
  exact ⟨And.right, fun h => ⟨⟨d.closes m w prior step take drawn, step w h.1⟩, h⟩⟩

end Deduction

/-- In Gettier's Case II Smith passes directly from (f) to a disjunction. -/
def car : Chain := grounds Ford.actual Ford.start

theorem rental :
    (Gettier.conclusion .barcelona).JTB ∧ ¬ car.immediate ∧
      ¬ Revised (Gettier.conclusion .barcelona) car := by
  have h := Gettier.case_ii
  exact ⟨h.passes, h.falsePremise, fun full => h.falsePremise full.2.1⟩

namespace Testimony

/-- The report concerns Jones's history. The recollection concerns
Smith's close acquaintance with Brown and his favorable memory of him. -/
structure Signal where
  report : Prop
  recollection : Prop

inductive Source where
  | informed
  | mixedUp
  | fabricated

structure World where
  signal : Signal
  reliable : Prop
  source : Source
  history : Prop
  current : Prop

/-- Proxy for Brown knowing the reported history. An informed report
must also be correct. Brown's general reliability does not guarantee this. -/
def informedHistory (w : World) : Prop := w.source = .informed ∧ w.history

/-- Clark distinguishes the truth of what Brown says from the truth
of Smith's assumption that Brown knows it. Both appear here. -/
def chain (w : World) : Chain :=
  ⟨w.history, [informedHistory w, w.signal.report, w.reliable, w.signal.recollection]⟩

/-- A literal reading of just the replies numbered (3), (5) and (7).
This records the occurrence of the report without unpacking it. -/
def replies (w : World) : Chain :=
  ⟨w.signal.report, [w.reliable, w.signal.recollection]⟩

/-- Three defeasible expectations model why Smith trusts the testimony
and infers continuing ownership. They constrain the favored alternatives. -/
def ordinary (w : World) : Prop :=
  (w.signal.recollection → w.reliable) ∧
  (w.signal.report → w.reliable → informedHistory w) ∧
  (w.history → w.current)

def expected (s : Signal) : World :=
  ⟨s, s.recollection, .informed, s.report ∧ s.recollection, s.report ∧ s.recollection⟩

def evidence : Evidence World Signal where
  signal := World.signal
  normal := ordinary
  available := fun w =>
    ⟨expected w.signal, rfl, id, fun report reliable => ⟨rfl, report, reliable⟩, id⟩

/-- The subject can reasonably take Brown to know even in cases where
Brown goes wrong. The same cues support the history and the present claim. -/
theorem support_iff (w : World) :
    (evidence.Supported w informedHistory ∧ evidence.Supported w World.history ∧
      evidence.Supported w World.current) ↔ w.signal.report ∧ w.signal.recollection := by
  constructor
  · intro h
    exact h.2.2 (expected w.signal)
      ⟨rfl, id, fun report reliable => ⟨rfl, report, reliable⟩, id⟩
  · intro cues
    have knows : evidence.Supported w informedHistory := by
      intro v h
      have same : v.signal = w.signal := h.1
      have obs : v.signal.report ∧ v.signal.recollection := same.symm ▸ cues
      exact h.2.2.1 obs.1 (h.2.1 obs.2)
    exact ⟨knows, fun v h => (knows v h).2, fun v h => h.2.2.2 (knows v h).2⟩

/-- Clark leaves open whether failing to appreciate the force of good
evidence defeats justification. These two readings keep that choice local. -/
inductive Standard where
  | support
  | reflective

structure Response where
  accepts : Prop
  appreciates : Prop

def belief (w : World) (r : Response) (s : Standard) : Gettier.Belief where
  content := w.current
  accepted := r.accepts
  justified := evidence.Supported w World.current ∧ (s = .reflective → r.appreciates)

/-- Smith accepts the conclusion and sees the force of the evidence in
the two narrative cases. The controls below vary these choices. -/
def claim (w : World) : Gettier.Belief := belief w ⟨True, True⟩ .reflective

/-- Across the testimony model, a full chain supplies the cues needed for
defeasible support. The stricter reading still requires appreciation. -/
theorem reflective_iff (w : World) (r : Response) :
    Revised (belief w r .reflective) (chain w) ↔
      w.current ∧ r.accepts ∧ (chain w).Full ∧ r.appreciates := by
  constructor
  · exact fun h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2.2 rfl⟩
  · rintro ⟨now, accepted, full, sees⟩
    have cues : w.signal.report ∧ w.signal.recollection :=
      ⟨full.2 _ (by simp [chain]), full.2 _ (by simp [chain])⟩
    exact ⟨⟨now, accepted, ((support_iff _).mpr cues).2.2, fun _ => sees⟩, full⟩

/-- The observable report and Smith's favorable recollection are held fixed.
Brown is generally reliable even in the cases of an exceptional lapse. -/
def scenario (source : Source) (history current : Prop) : World :=
  ⟨⟨True, True⟩, True, source, history, current⟩

theorem scenario_jtb (s : Source) (past : Prop) :
    (claim (scenario s past True)).JTB :=
  ⟨trivial, trivial, ((support_iff _).mpr ⟨trivial, trivial⟩).2.2, fun _ => trivial⟩

def mistake := scenario .mixedUp False True
def guess := scenario .fabricated True True
def accurate := scenario .informed True True
def sold := scenario .informed True False

/-- Brown confused Jones with someone else. Jones just bought a Ford.
Smith's inference starts with a justified but false history. -/
theorem confusion :
    (claim mistake).JTB ∧ evidence.Supported mistake World.history ∧
      ¬(chain mistake).immediate ∧ ¬Immediate (claim mistake) (chain mistake) ∧
      ¬Revised (claim mistake) (chain mistake) :=
  ⟨scenario_jtb .., ((support_iff _).mpr ⟨trivial, trivial⟩).2.1, id,
    fun h => h.2, fun h => h.2.1⟩

/-- Brown made up an accurate story. The first repair passes, but Smith
mistakenly relies on Brown's knowing the history. -/
theorem invention :
    Immediate (claim guess) (chain guess) ∧ evidence.Supported guess informedHistory ∧
      ¬informedHistory guess ∧ ¬Revised (claim guess) (chain guess) := by
  have wrong : ¬informedHistory guess := fun h => Source.noConfusion h.1
  exact ⟨⟨scenario_jtb .., trivial⟩, ((support_iff _).mpr ⟨trivial, trivial⟩).1, wrong,
    fun h => wrong (h.2.2 _ List.mem_cons_self)⟩

/-- Checking only the occurrence of the report, Brown's ordinary character
and Smith's recollection would miss both defects. -/
theorem literal_replies :
    Revised (claim mistake) (replies mistake) ∧ Revised (claim guess) (replies guess) := by
  have full (s : Source) (past : Prop) : (replies (scenario s past True)).Full := by
    simp [Chain.Full, replies, scenario]
  exact ⟨⟨scenario_jtb .., full ..⟩, ⟨scenario_jtb .., full ..⟩⟩

theorem informed_full (now : Prop) : (chain (scenario .informed True now)).Full := by
  simp [Chain.Full, chain, scenario, informedHistory]

/-- Substitute an informed source, keeping the true history and present
ownership unchanged. This gives a positive instance of the revision. -/
theorem informed :
    accurate.signal = guess.signal ∧ accurate.history = guess.history ∧
      accurate.current = guess.current ∧ Revised (claim accurate) (chain accurate) :=
  ⟨rfl, rfl, rfl, scenario_jtb .., informed_full _⟩

/-- Clark's inference is defeasible. A sale after the period described
by Brown preserves every ground but falsifies the conclusion. -/
theorem sale :
    (chain sold).Full ∧ (claim sold).accepted ∧ (claim sold).justified ∧
      ¬(claim sold).content ∧ ¬Revised (claim sold) (chain sold) ∧
      ¬Entails World.history World.current :=
  ⟨informed_full _, trivial, ⟨((support_iff _).mpr ⟨trivial, trivial⟩).2.2, fun _ => trivial⟩,
    id, fun h => h.1.1, fun h => h sold trivial⟩

/-- Withhold only Smith's appreciation. The evidence-only reading passes.
The reflective reading retains the separate justification requirement. -/
theorem appreciation :
    let r : Response := ⟨True, False⟩
    Revised (belief accurate r .support) (chain accurate) ∧
    ¬(belief accurate r .reflective).justified ∧
    ¬Revised (belief accurate r .reflective) (chain accurate) := by
  intro r
  have support := ((support_iff accurate).mpr ⟨trivial, trivial⟩).2.2
  refine ⟨⟨⟨trivial, trivial, support, ?_⟩, informed_full _⟩, fun h => h.2 rfl, ?_⟩
  · intro impossible
    contradiction
  · exact fun h => ((reflective_iff accurate r).mp h).2.2.2

end Testimony
end Philosophy.Epistemology.Knowledge.Clark
end
