module

public import Init

@[expose] public section
namespace Philosophy.Logic.Studies.Outputs

/-!
# Input/output logics

Paul McNamara and Frederik Van De Putte, *Deontic Logic*, SEP
[§6.1](https://plato.stanford.edu/entries/logic-deontic/#JorgDileProcSemaForDeonLogi).
David Makinson and Leendert van der Torre,
[Input/Output Logics](https://orbilu.uni.lu/bitstream/10993/26428/1/10.1.1.114.6153.pdf),
§§3.1, 4.1, 5.1. We use their intersection definitions.

In a finite propositional language take W to be all Boolean valuations.
Represent a formula or a closed theory by its set of models. Extending
a theory now shrinks that set. An empty set of models represents the
inconsistent theory containing every formula. A norm is a directed pair.
Only its head contributes to the output when its body follows from the
input. The general results also work over arbitrary W.
-/

abbrev Claim (W : Type) := W → Prop
abbrev Code (W : Type) := List (Claim W × Claim W)

variable {W : Type}

/-- Every model of the input satisfies the conclusion. -/
def entails (a p : Claim W) := ∀ w, a w → p w

/-- The worlds satisfying all the heads triggered by b. -/
def heads (g : Code W) (b : Claim W) : Claim W :=
  fun w => ∀ n ∈ g, entails b n.1 → n.2 w

/-- In the paper's sense, a complete extension has one model or none. -/
def complete (b : Claim W) :=
  (∀ w, ¬ b w) ∨ ∃ v, b v ∧ ∀ w, b w → w = v

/-- Keep precisely the extensions that also support the heads they trigger. -/
def stable (g : Code W) (b : Claim W) := entails b (heads g b)

/-- Each eligible extension must produce p from its triggered heads alone.
The empty extension is eligible under every combination of the two switches. -/
def output (split reuse : Bool) (g : Code W) (a p : Claim W) :=
  ∀ b, entails b a → (split = true → complete b) → (reuse = true → stable g b) →
    entails (heads g b) p

abbrev out₁ := @output W false false
abbrev out₂ := @output W true false
abbrev out₃ := @output W false true
abbrev out₄ := @output W true true

variable {g : Code W} {a b p q : Claim W} {s r : Bool}

/-- For simple-minded output the weakest extension already suffices.
This recovers the direct definition Cn(G(Cn(A))) of §3.1. -/
theorem simple_iff : out₁ g a p ↔ entails (heads g a) p := by
  constructor
  · exact fun h => h a (fun _ hx => hx) (fun e => Bool.noConfusion e) (fun e => Bool.noConfusion e)
  · exact fun h _ sub _ _ w hw => h w (fun n hn hit => hw n hn (fun v hv => hit v (sub v hv)))

/-- Factual detachment is available in all four operations. -/
theorem detach (norm : (a, p) ∈ g) : output s r g a p :=
  fun _ sub _ _ _ h => h (a, p) norm sub

/-- OR. Each complete extension supports one disjunct, so the common
output survives. An inconsistent extension supports both. -/
theorem by_cases (left : output true r g a p) (right : output true r g b p) :
    output true r g (fun w => a w ∨ b w) p := by
  intro c sub full closed
  rcases full rfl with none | ⟨v, hv, one⟩
  · exact left c (fun w hw => (none w hw).elim) full closed
  · rcases sub v hv with ha | hb
    · exact left c (fun w hw => (one w hw).symm ▸ ha) full closed
    · exact right c (fun w hw => (one w hw).symm ▸ hb) full closed

/-- Cumulative transitivity. Each stable extension already includes the
first output, so one can use it together with the original input. -/
theorem cumulative (first : output s true g a p)
    (next : output s true g (fun w => a w ∧ p w) q) : output s true g a q := by
  intro c sub full closed
  apply next c _ full closed
  exact fun w hw => ⟨sub w hw, first c sub full closed w (closed rfl w hw)⟩

theorem chain (first : output s true g a p) (norm : (p, q) ∈ g) : output s true g a q :=
  cumulative first (fun _ sub _ _ _ h => h (p, q) norm (fun w hw => (sub w hw).2))

namespace Fire

/-- Four independent atoms. Reports and responses can vary separately. -/
structure Scene where
  smoke : Bool
  heat : Bool
  alarm : Bool
  call : Bool

def smoke : Claim Scene := fun w => w.smoke = true
def heat : Claim Scene := fun w => w.heat = true
def alarm : Claim Scene := fun w => w.alarm = true
def call : Claim Scene := fun w => w.call = true
def warning : Claim Scene := fun w => smoke w ∨ heat w

/-- Smoke or heat independently requires an alarm. An alarm requires a call. -/
def rules : Code Scene := [(smoke, alarm), (heat, alarm), (alarm, call)]

theorem responses {c : Claim Scene} {w : Scene} :
    heads rules c w ↔
    ((entails c smoke → alarm w) ∧ (entails c heat → alarm w) ∧ (entails c alarm → call w)) := by
  simp [heads, rules]

/-- The input triggers a duty. Even full reuse and case analysis do not
make the presence of smoke itself obligatory. -/
theorem trigger (s r : Bool) :
    output s r rules smoke alarm ∧ ¬ output s r rules smoke smoke := by
  refine ⟨detach (by simp [rules]), ?_⟩
  let v : Scene := ⟨true, false, true, true⟩
  intro h
  have bad := h (fun w => w = v) (by rintro _ rfl; rfl)
    (fun _ => Or.inr ⟨v, rfl, fun _ hw => hw⟩)
    (by
      rintro _ _ rfl
      exact responses.mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
    ⟨false, false, true, true⟩ (responses.mpr ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
  exact Bool.noConfusion bad

/-- Reuse alone cannot resolve a disjunction. The entire input set is
already stable, since it triggers none of the three norms. -/
theorem disjunction (r : Bool) :
    output true r rules warning alarm ∧ ¬ output false r rules warning alarm := by
  refine ⟨by_cases (a := smoke) (b := heat) (detach (by simp [rules]))
    (detach (by simp [rules])), ?_⟩
  have noHeads : ∀ w, heads rules warning w := by
    intro w
    apply responses.mpr
    exact ⟨fun h => Bool.noConfusion (h ⟨false, true, false, false⟩ (Or.inr rfl)),
      fun h => Bool.noConfusion (h ⟨true, false, false, false⟩ (Or.inl rfl)),
      fun h => Bool.noConfusion (h ⟨true, false, false, false⟩ (Or.inl rfl))⟩
  exact fun h => Bool.noConfusion (h warning (fun _ hw => hw) (fun e => Bool.noConfusion e)
    (fun _ w _ => noHeads w) ⟨false, false, false, false⟩ (noHeads _))

/-- Without reuse even a complete report of smoke with a silent alarm
can trigger just the alarm. With reuse the call follows from smoke alone. -/
theorem escalation (s : Bool) :
    output s true rules smoke call ∧ ¬ output s false rules smoke call := by
  refine ⟨chain (trigger s true).1 (by simp [rules]), ?_⟩
  let v : Scene := ⟨true, false, false, false⟩
  intro h
  have bad := h (fun w => w = v) (by rintro _ rfl; rfl)
    (fun _ => Or.inr ⟨v, rfl, fun _ hw => hw⟩) (fun e => Bool.noConfusion e)
    ⟨false, false, true, false⟩
    (responses.mpr ⟨fun _ => rfl, fun _ => rfl, fun ha => Bool.noConfusion (ha v rfl)⟩)
  exact Bool.noConfusion bad

end Fire
end Philosophy.Logic.Studies.Outputs
end
