module

public import Init

/-!
# Appeals to expert opinion

We use Leo Groarke's full-premise version of the scheme in *Informal
Logic* §4.4. The analyst supplies assessments of credibility, domain,
trust and evidence. A proposition picks out the situations in which
it holds. Other reports are already selected for relevance and expertise.

The model adds two choices. A source's assertion must be satisfiable
to support a paraphrase. Consistency with the other reports means
compatibility with them jointly. We compare checking the conclusion
with checking the actual assertion. Neither check guarantees truth or
models the back-and-forth of raising a critical question.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Argumentation

structure Appeal (Field World : Type) where
  expertise : Field → Prop
  topic : Field
  credible : Prop
  trusted : Prop
  evidence : Prop
  assertion : World → Prop
  conclusion : World → Prop

variable {Field World : Type}

/-- A justified attribution of a claim to a source. A weaker assertion
cannot be silently strengthened in reporting what the source said. -/
def conveys (source claim : World → Prop) :=
  (∃ w, source w) ∧ ∀ w, source w → claim w

/-- The questions about the source and the attribution, before consulting peers. -/
def qualified (a : Appeal Field World) :=
  a.credible ∧ a.expertise a.topic ∧ a.trusted ∧ a.evidence ∧
    conveys a.assertion a.conclusion

def agrees (reports : List (World → Prop)) (w : World) :=
  ∀ r ∈ reports, r w

/-- Test the proposed conclusion against the other experts' reports. -/
def supports (a : Appeal Field World) (reports : List (World → Prop)) :=
  qualified a ∧ ∃ w, a.conclusion w ∧ agrees reports w

/-- A stronger variant also checks what the source actually asserted. -/
def coherent (a : Appeal Field World) (reports : List (World → Prop)) :=
  qualified a ∧ ∃ w, a.assertion w ∧ agrees reports w

theorem from_assertion {a : Appeal Field World} {rs : List (World → Prop)}
    (h : coherent a rs) : supports a rs := by
  obtain ⟨ok, w, hw, hrs⟩ := h
  exact ⟨ok, w, ok.2.2.2.2.2 w hw, hrs⟩

/-- Given current support, adding a peer report defeats it precisely
when that report rules out every surviving way to sustain the claim. -/
theorem defeat_iff {a : Appeal Field World} {rs : List (World → Prop)}
    (h : supports a rs) (new : World → Prop) :
    ¬supports a (new :: rs) ↔ ∀ w, a.conclusion w → agrees rs w → ¬new w := by
  constructor
  · intro loss w hw hrs hn
    apply loss
    refine ⟨h.1, w, hw, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with e | old
    · exact e.symm ▸ hn
    · exact hrs r old
  · rintro conflict ⟨_, w, hw, all⟩
    exact conflict w hw (fun r hr => all r (List.mem_cons_of_mem _ hr))
      (all new List.mem_cons_self)

namespace Letter

/-!
A constructed archive problem. Three possible dates survive an initial
catalogue search. The handwriting report speaks to dating. We grant
favorable assessments of its author and evidence for the exercise.
-/

inductive Year where
  | y1888 | y1892 | y1912
  deriving DecidableEq

inductive FieldOfStudy where
  | dating | authorship
  deriving DecidableEq

open Year FieldOfStudy

def early (y : Year) := y = y1888 ∨ y = y1892

def handwriting : Appeal FieldOfStudy Year where
  expertise f := f = dating
  topic := dating
  credible := True
  trusted := True
  evidence := True
  assertion := early
  conclusion := early

/-- Postmark and watermark reports each leave two possible dates. -/
def postmark (y : Year) := y = y1888 ∨ y = y1912
def watermark (y : Year) := y = y1892 ∨ y = y1912

theorem endorsed : qualified handwriting :=
  ⟨trivial, rfl, trivial, trivial, ⟨y1888, .inl rfl⟩, fun _ h => h⟩

/-- A report placing the letter before 1900 cannot be quoted for
1888 alone, even if a separate postmark report would narrow the date. -/
theorem attribution :
    supports handwriting [postmark] ∧
    ¬supports { handwriting with conclusion := (· = y1888) } [postmark] := by
  constructor
  · exact ⟨endorsed, y1888, .inl rfl, by simp [agrees, postmark]⟩
  · intro h
    have e : y1892 = y1888 := h.1.2.2.2.2.2 y1892 (.inr rfl)
    cases e

/-- Each peer alone leaves an early date. The reports jointly agree
on 1912 alone, so an appeal cannot survive on pairwise checks. -/
theorem combined :
    supports handwriting [postmark] ∧ supports handwriting [watermark] ∧
    (∀ y, agrees [watermark, postmark] y ↔ y = y1912) ∧
    ¬supports handwriting [watermark, postmark] := by
  refine ⟨attribution.1, ⟨endorsed, y1892, .inr rfl, by simp [agrees, watermark]⟩,
    ?_, (defeat_iff attribution.1 watermark).mpr ?_⟩
  · intro y
    cases y <;> simp [agrees, postmark, watermark]
  · intro y
    cases y <;> simp [handwriting, early, agrees, postmark, watermark]

/-- A blind spot. The expert reports exactly 1888. A weaker conclusion
can agree with the watermark at 1892 even though the report cannot. -/
theorem weak_summary :
    let specific := { handwriting with assertion := (· = y1888) }
    supports specific [watermark] ∧ ¬coherent specific [watermark] := by
  constructor
  · exact ⟨⟨trivial, rfl, trivial, trivial, ⟨y1888, rfl⟩, fun _ h => .inl h⟩,
      y1892, .inr rfl, by simp [agrees, watermark]⟩
  · rintro ⟨_, y, hy, h⟩
    change y = y1888 at hy
    subst y
    simp [agrees, watermark] at h

end Letter
end Philosophy.Logic.Studies.Argumentation
