module

public import Philosophy.Arguments.Dream.Reconstruction

/-!
# Descartes — The dream argument

An unanswerable challenge from a dream undermines the reflective assurance sought in Meditation
I.
-/

@[expose] public section
namespace Philosophy.Arguments.Dream

namespace Comparison
open Reconstruction

-- Four modes of apparent inquiry, with a single salient fire scene.
inductive Mode where
  | blank | imagined | confused | deliberate
  deriving DecidableEq
open Mode

def seems (m : Mode) := m ≠ blank
def commits (m : Mode) := m = confused ∨ m = deliberate
def rational (m : Mode) := m = deliberate

structure Occasion where
  asleep : Bool
  fire : Bool
  mode : Mode
  deriving DecidableEq

def awake (v : Occasion) := v.asleep = false
def fireside (v : Occasion) := v.fire = true
def scene (v : Occasion) := decide (v.mode ≠ blank)
def now : Occasion := ⟨false,true,deliberate⟩

abbrev Filter := Mode → Prop
def considered (q : Filter) (v : Occasion) := q v.mode
def secure (q : Filter) (xs : List Occasion) (p : Occasion → Prop) :=
  ∀ v ∈ xs, considered q v → p v

theorem knowledge (q : Filter) (xs : List Occasion) (p : Occasion → Prop)
    (actual : p now) (h : ∀ m, q m → seems m) :
    secure q xs p ↔ Knows scene (fun _ v => v ∈ xs ∧ considered q v)
      (fun _ => True) p now := by
  constructor
  · exact fun e => ⟨trivial,actual,fun v k => e v k.1.1 k.1.2⟩
  intro k v mem yes
  exact k.2.2 v ⟨⟨mem,yes⟩,decide_eq_true (h v.mode yes)⟩

def alternative (m : Mode) : Occasion := ⟨true,false,m⟩
def illusion : Occasion := ⟨false,false,deliberate⟩
def dozer : Occasion := ⟨true,true,imagined⟩
def pure := [now,alternative imagined]
def rival := [alternative confused]
def onlyDreamt (xs : List Occasion) := ∀ v ∈ xs, v.asleep = true → ¬ commits v.mode

-- A panel separates what the actual theory permits from additional
-- cases permitted by other accounts of dreaming still open to reflection.
structure Reading where
  qualifies : Filter
  admitRivals : Bool

def checks (r : Reading) (xs more : List Occasion) (p : Occasion → Prop) :=
  secure r.qualifies xs p ∧ (r.admitRivals = true → secure r.qualifies more p)

def apparent : Reading := ⟨seems,true⟩
def factual : Reading := ⟨commits,false⟩

-- Keep the factual description of a simulated act and of mere appearance
-- fixed even in a theory counting both as threats to reflective certainty.
def record := ∀ m, seems m → secure seems [now,alternative m] fireside
def seem := ∃ v ∈ pure, commits v.mode ∧ ¬ awake v
def near := ∀ xs, dozer ∈ xs → (∀ v ∈ xs, seems v.mode → fireside v) →
    secure seems xs fireside
def strong (r : Reading) :=
  ∀ xs more, (∃ v ∈ xs, commits v.mode ∧ ¬ awake v) → ¬ checks r xs more awake
def known (r : Reading) :=
  ∀ xs more, onlyDreamt xs → onlyDreamt more → checks r xs more awake
def hidden (r : Reading) :=
  ∀ xs more, onlyDreamt xs → (∃ v ∈ more, commits v.mode ∧ ¬ awake v) → checks r xs more awake
def alone (r : Reading) :=
  ∀ xs more, onlyDreamt xs → onlyDreamt more → illusion ∈ xs → checks r xs more fireside

theorem stable : ¬ record ∧ ¬ seem ∧ near := by
  refine ⟨?_,?_,fun _ _ h => h⟩
  · intro h
    have f := h imagined (by simp [seems]) (alternative imagined) (by simp) (by simp [considered,alternative,seems])
    cases f
  simp [seem,pure,commits,awake,now,alternative]

theorem actual_cases :
    onlyDreamt pure ∧ onlyDreamt (illusion::pure) ∧
    (∃ v ∈ rival, commits v.mode ∧ ¬ awake v) ∧
    dozer ∈ [now,dozer] ∧ secure seems [now,dozer] fireside := by
  simp [onlyDreamt,pure,now,illusion,rival,alternative,commits,awake,dozer,secure,fireside]

theorem common (r : Reading) (covers : ∀ m, commits m → r.qualifies m) :
    strong r ∧ ¬ alone r := by
  constructor
  · rintro xs more ⟨v,h,c,d⟩ ok
    exact d (ok.1 v h (covers _ c))
  intro h
  have bad := (h _ _ actual_cases.2.1 actual_cases.1 (by simp)).1
    illusion (by simp) (covers _ (.inr rfl))
  cases bad

theorem thin :
    ¬ record ∧ ¬ seem ∧ strong apparent ∧ ¬ known apparent ∧
    ¬ hidden apparent ∧ ¬ alone apparent ∧ near := by
  have h := common apparent (by simp [apparent,seems,commits])
  have bad : ∀ ys, ¬ checks apparent pure ys awake := by
    intro ys yes
    have n := yes.1 (alternative imagined) (by simp [pure]) (by simp [considered,apparent,seems,alternative])
    cases n
  exact ⟨stable.1,stable.2.1,h.1,fun k => bad _ (k _ _ actual_cases.1 actual_cases.1),
    fun k => bad _ (k _ _ actual_cases.1 actual_cases.2.2.1),h.2,stable.2.2⟩

theorem guarantee (xs : List Occasion) : secure commits xs awake ↔ onlyDreamt xs := by
  simp only [secure,considered,awake,onlyDreamt]
  grind

theorem thick :
    ¬ record ∧ ¬ seem ∧ strong factual ∧ known factual ∧
    hidden factual ∧ ¬ alone factual ∧ near := by
  have h := common factual (fun _ => id)
  have k : ∀ xs ys, onlyDreamt xs → checks factual xs ys awake :=
    fun _ _ t => ⟨(guarantee _).2 t,by simp [factual]⟩
  exact ⟨stable.1,stable.2.1,h.1,fun x y t _ => k x y t,
    fun x y t _ => k x y t,h.2,stable.2.2⟩

def reflective : Reading := ⟨commits,true⟩

theorem reflection (xs more : List Occasion) :
    checks reflective xs more awake ↔ onlyDreamt xs ∧ onlyDreamt more := by
  simp [checks,reflective,guarantee]

theorem revision :
    ¬ record ∧ ¬ seem ∧ strong reflective ∧ known reflective ∧
    ¬ hidden reflective ∧ ¬ alone reflective ∧ near := by
  have h := common reflective (fun _ => id)
  refine ⟨stable.1,stable.2.1,h.1,fun x y a b => (reflection x y).2 ⟨a,b⟩,?_,h.2,stable.2.2⟩
  intro k
  have g := (reflection pure rival).mp (k pure rival actual_cases.1 actual_cases.2.2.1)
  exact g.2 (alternative confused) (by simp [rival]) rfl (.inl rfl)

def directed : Reading := ⟨rational,true⟩
theorem rational_only :
    ¬ record ∧ ¬ seem ∧ ¬ strong directed ∧ known directed ∧
    ¬ hidden directed ∧ ¬ alone directed ∧ near := by
  refine ⟨stable.1,stable.2.1,?_,?_,?_,?_,stable.2.2⟩
  · intro h
    apply h rival pure actual_cases.2.2.1
    simp [checks,directed,secure,rival,pure,considered,rational,awake,alternative,now]
  · have k : ∀ xs, onlyDreamt xs → secure rational xs awake := by
      intro xs h v mem j
      exact (guarantee xs).mpr h v mem (.inr j)
    exact fun x y a b => ⟨k x a,fun _ => k y b⟩
  · intro h
    have w := h pure [alternative deliberate] actual_cases.1
      ⟨alternative deliberate,by simp,Or.inr rfl,by simp [awake,alternative]⟩
    have bad := w.2 rfl (alternative deliberate) (by simp) rfl
    cases bad
  intro h
  have bad := (h _ _ actual_cases.2.1 actual_cases.1 (by simp)).1 illusion (by simp) rfl
  cases bad

-- Test precisely which new worlds can cost a claim.
theorem added_risk (q : Filter) (xs ys : List Occasion) (p : Occasion → Prop)
    (safe : secure q xs p) :
    ¬ checks ⟨q,true⟩ xs ys p ↔ ∃ v ∈ ys, q v.mode ∧ ¬ p v := by
  constructor
  · intro k
    apply Classical.byContradiction
    intro h
    exact k ⟨safe, fun _ v hv ok => Classical.byContradiction fun bad => h ⟨v,hv,ok,bad⟩⟩
  rintro ⟨v,mem,ok,no⟩ h
  exact no (h.2 rfl v mem ok)

theorem lost_agency :
    let x := rival ++ pure
    checks directed x [] awake ∧ ¬ checks reflective x [] awake ∧
    ¬ checks apparent [now,alternative imagined] [] awake ∧
    checks apparent [now,alternative blank] [] awake := by
  simp [checks,directed,reflective,apparent,secure,rival,pure,considered,rational,
    commits,awake,seems,alternative,now]

theorem return_fire (m : Mode) (h : seems m) :
    let worlds : List Occasion := [now,alternative m]
    ¬ secure seems worlds fireside ∧ ¬ secure seems worlds awake ∧
    (secure commits worlds fireside ↔ ¬ commits m) := by
  simp [secure,considered,awake,fireside,commits,alternative,now,h]

-- The same two-occurrence comparison as in the archived error dream.
theorem archive (m : Mode) (h : seems m) (believes : Bool → Prop) :
    let pick := fun b : Bool => if b then now else alternative m
    ¬ Knows (scene ∘ pick) AllCases believes (fireside ∘ pick) true ∧
    ¬ Knows (scene ∘ pick) AllCases believes (fun b => ¬ (pick b).asleep = true) true := by
  let pick := fun b : Bool => if b then now else alternative m
  have d : ErrorDream (scene ∘ pick) (fun b => (pick b).asleep = true)
      (fireside ∘ pick) true := by
    refine ⟨by simp [pick,now],rfl,false,rfl,?_,by simp [pick,fireside,alternative]⟩
    exact decide_eq_true h
  exact dream_defeat d believes

theorem rival_only :
    checks directed pure rival awake ∧ ¬ checks reflective pure rival awake ∧
    checks factual pure rival awake ∧
    ¬ checks directed pure [alternative deliberate] awake ∧
    ¬ checks directed [now,alternative deliberate] [] awake := by
  simp [checks,directed,reflective,factual,secure,rival,pure,considered,rational,
    commits,awake,alternative,now]
end Comparison

end Philosophy.Arguments.Dream
end
