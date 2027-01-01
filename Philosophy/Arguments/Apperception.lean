module

public import Philosophy.Arguments.Apperception.Readings
public import Philosophy.Arguments.Apperception.Comparison

/-!
# Kant — Unity of apperception

Keep finite synthesis. Permit indirect access to required constituents of the evidence even
when the parts play no separate role as reasons.
-/

@[expose] public section
namespace Philosophy.Arguments.Apperception

namespace Revision
open Comparison

open Token
variable {X : Type}
-- part a b means b cannot be represented in this episode without a.
inductive Includes (part : X → X → Prop) (a : X) : X → Prop
  | whole : Includes part a a
  | partOf {b c} : Includes part a b → part b c → Includes part a c

def extendsTo (d : Episode X) (part : X → X → Prop) : Episode X :=
  {d with judgment := fun a => ∃ b, Includes part a b ∧ Ground d b,
          reason := fun _ _ => False}

theorem transfer (d : Episode X) (p : X → X → Prop) (xs : List X) :
    licenses (extendsTo d p) .cog True xs ↔
    ∀ a ∈ xs, d.understanding ∧ d.occurs a ∧ ∃ b, Includes p a b ∧ Ground d b := by
  rw [Comparison.coverage]
  have k (a : X) : Ground (extendsTo d p) a ↔ ∃ b, Includes p a b ∧ Ground d b := by
    constructor
    · intro g
      exact (start _ _ g).resolve_right (by simp [extendsTo])
    exact fun h => .endPoint a h
  simp [due,k]
  rfl

-- x is the obscure detail, y the current evidence, j the judgment.
def episode := rational [x,y,j] [(y,j)]
def parts (seen : Bool) (a b : Token) := a = x ∧ b = y ∧ seen = true

theorem old :
    licenses episode .all True [x,y,j] ∧ ¬ licenses episode .cog True [x,y,j] ∧
    licenses episode .cog True [y,j] := by
  simp [coverage,due,episode,rational]
  refine ⟨fun g => ?_,.earlier y j ⟨rfl,rfl⟩ (.endPoint _ rfl),.endPoint _ rfl⟩
  have k := start _ _ g
  simp at k

theorem original (d : Episode X) (p : X → X → Prop) (xs : List X)
    (k : ∀ a b, p a b → Ground d b → Ground d a) :
    licenses (extendsTo d p) .cog True xs ↔ licenses d .cog True xs := by
  rw [transfer,coverage]
  simp only [due,reduceCtorEq,false_or]
  have link {a b} (h : Includes p a b) : Ground d b → Ground d a := by
    induction h with
    | whole => exact id
    | partOf t l ih => exact fun g => ih (k _ _ l g)
  constructor
  · intro h a u
    obtain ⟨i,o,b,s,t⟩ := h a u
    exact ⟨i,o,link s t⟩
  intro h a u
  obtain ⟨i,o,t⟩ := h a u
  exact ⟨i,o,a,.whole,t⟩

theorem revised (s : Bool) :
    licenses (extendsTo episode (parts s)) .cog True [x,y,j] ↔ s = true := by
  cases s
  · rw [original episode _ _ (by simp [parts])]
    exact iff_of_false old.2.1 (by decide)
  refine iff_of_true ((transfer ..).mpr ?_) rfl
  have h := (coverage ..).mp old.2.2
  have g (t : Token) (l : t ∈ [y,j]) : Ground episode t :=
    (h t l).2.2.resolve_left (by simp)
  intro a i
  refine ⟨trivial,i,?_⟩
  cases a with
  | x => exact ⟨y,.partOf .whole ⟨rfl,rfl,rfl⟩,g y (by simp)⟩
  | y => exact ⟨y,.whole,g y (by simp)⟩
  | j => exact ⟨j,.whole,g j (by simp)⟩

def localParts (d : Episode X) (p : X → X → Prop) (a b : X) :=
  p a b ∧ d.occurs a ∧ d.occurs b
def restrict (d : Episode X) (p : X → X → Prop) :=
  extendsTo (inside d) (localParts d p)

theorem conservative (d : Episode X) (xs : List X)
    (k : ∀ a b, d.reason a b → d.occurs a ∧ d.occurs b) :
    licenses (restrict d (fun _ _ => False)) .cog True xs ↔ licenses d .cog True xs := by
  unfold restrict
  rw [unchanged d k]
  exact original d _ _ (by simp [localParts])

theorem retest (s : Bool) :
    licenses (restrict episode (parts s)) .cog True [x,y,j] ↔ s = true := by
  have e : localParts episode (parts s) = parts s := by
    funext a b
    cases a <;> cases b <;> simp [localParts,episode,rational,parts]
  have k : inside episode = episode :=
    within _ _ (by simp)
  rw [restrict,k,e,revised]

def mediated (a b : Token) := (a = x ∧ b = y) ∨ (a = y ∧ b = j)
def face (present : Bool) := rational (if present then [x,y,j] else [x,j]) []

theorem obstruction (b : Bool) :
    licenses (extendsTo (face b) mediated) .cog True [x,j] ∧
    (licenses (restrict (face b) mediated) .cog True [x,j] ↔ b = true) := by
  have g : Ground (face b) j := .endPoint _ ⟨rfl,by cases b <;> simp⟩
  have t : licenses (extendsTo (face b) mediated) .cog True [x,j] := by
    apply (transfer ..).mpr
    intro a h
    refine ⟨trivial,?_,j,?_,g⟩
    · simp at h
      rcases h with rfl|rfl <;> cases b <;> simp [face,rational]
    simp at h
    rcases h with rfl|rfl
    · exact .partOf (.partOf .whole (.inl ⟨rfl,rfl⟩)) (.inr ⟨rfl,rfl⟩)
    exact .whole
  refine ⟨t,?_⟩
  cases b
  · have e : localParts (face false) mediated = fun _ _ => False := by
      funext a b
      cases a <;> cases b <;> simp [localParts,mediated,face,rational]
    rw [restrict,e,original _ _ _ (by simp)]
    have k : inside (face false) = face false := within _ _ (by simp)
    rw [k]
    exact iff_of_false (fun h => trigger [x,j] [] (by simp)
      (((coverage ..).mp h x (by simp)).2.2.resolve_left (by simp))) (by decide)
  have e : localParts (face true) mediated = mediated := by
    funext a b
    cases a <;> cases b <;> simp [localParts,mediated,face,rational]
  have k : inside (face true) = face true := within _ _ (by simp)
  rw [restrict,k,e]
  exact iff_of_true t rfl

end Revision

end Philosophy.Arguments.Apperception
end
