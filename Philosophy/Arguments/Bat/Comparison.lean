module

public import Philosophy.Arguments.Bat.Reconstruction

/-!
# Nagel — What is it like to be a bat?

Do the stated resources suffice for first-person grasp of this quality, and where another
subject is named, for attributing it to that person?
-/

@[expose] public section
namespace Philosophy.Arguments.Bat

namespace Comparison

open Reconstruction

variable {Q : Type} [DecidableEq Q]

structure Episode (Q : Type) where
  felt : Option Q := none
  attentive : Bool := false
  forget : Bool := false

def encounter (q : Q) (e : Episode Q) :=
  e.attentive && e.felt == some q

/-- Most recent episode first. A loss clears earlier memory. -/
def trace (q : Q) : List (Episode Q) → Bool
  | [] => false
  | e::past => encounter q e || (!e.forget && trace q past)

theorem origin (q : Q) (past : List (Episode Q)) (h : trace q past = true) :
    ∃ e ∈ past, e.attentive = true ∧ e.felt = some q := by
  induction past with
  | nil => contradiction
  | cons e es ih =>
    simp [trace,encounter] at h
    rcases h with he|he
    · exact ⟨e, by simp, he⟩
    obtain ⟨i,hi,ha⟩ := ih he.2
    exact ⟨i,by simp [hi],ha⟩

theorem erasure (q : Q) (recent : List (Episode Q)) (loss : Episode Q)
    (h : loss.forget = true) (a b : List (Episode Q)) :
    trace q (recent ++ loss::a) = trace q (recent ++ loss::b) := by
  induction recent with
  | nil => simp [trace,h]
  | cons _ _ ih => simp [trace, ih]

theorem requirement {K E D : Type}
    (mode : Q → K) (history : List (Episode Q)) (feel : E → Q) (d : E → D)
    (x : E) (absent : ∀ e ∈ history, ∀ q, e.felt = some q → mode q ≠ mode (feel x)) :
    ¬ Decodes d feel (fun q => trace q history = true) id := by
  let adopts (k : K) := ∃ e ∈ history, ∃ q, e.felt = some q ∧ mode q = k
  apply standpoint_barrier (adopts := adopts) (kind := mode) _ x _ d
  · intro c h
    obtain ⟨e,he,_,eq⟩ := origin c history h
    exact ⟨e,he,c,eq,rfl⟩
  · rintro ⟨e,he,q,hq,h⟩
    exact absent e he q hq h

structure Reader where
  current : Episode Bool := {}
  past : List (Episode Bool) := []
  recalls : Bool → Bool := fun _ => false
  imagines : Bool → Bool := fun _ => false
  recognizes : Bool → Bool := fun _ => false

abbrev Reading := Reader → Bool → Bool
def skills : Reading := fun r q => r.recalls q && r.imagines q && r.recognizes q
def direct : Reading := fun r q => encounter q r.current
def access : Reading := fun r q => trace q (r.current::r.past)

def ascribe (g : Reading) (r : Reader) (q : Bool) (options : List Bool) :=
  g r q && !options.isEmpty && options.all (· == q)

def sample (q : Bool) : Episode Bool := {felt := some q, attentive := true}
def scientist : Reader := {}
def first : Reader := {current := sample true}
def untried : Reader := {imagines := id}
def keeps : Reader := {past := [sample true], recalls := id, imagines := id, recognizes := id}

def localTests (g : Reading) :=
  (g scientist true, g first true, g untried true, g keeps true)
def others (g : Reading) :=
  (ascribe g first true [true], ascribe g keeps true [true,false], ascribe g keeps true [true])

theorem ability_result :
    localTests skills = (false,false,false,true) ∧
    others skills = (false,false,true) := by decide

theorem present_result :
    localTests direct = (false,true,false,false) ∧
    others direct = (true,false,false) := by decide

theorem history_result :
    localTests access = (false,true,false,true) ∧
    others access = (true,false,true) := by decide

def lost : Episode Bool := {forget := true}
def former : Reader := {past := [lost, sample true]}
def both : Reader := {past := [sample false, sample true], recalls := fun _ => true, imagines := fun _ => true, recognizes := fun _ => true}

theorem loss :
    access former true = false ∧
    access {former with current := sample true} true = true ∧
    access {former with past := sample true::former.past} true = true ∧
    access {former with current := {felt := some true}} true = false ∧
    access keeps false = false := by decide

theorem ambiguity (g : Reading) (r : Reader) (q : Bool) :
    ascribe g r q [true,false] = false := by cases q <;> simp [ascribe]

theorem complete_range :
    (∀ q, access both q = true ∧ skills both q = true) ∧
    (∀ q, ascribe access both q [true,false] = false) ∧
    (∀ q, ascribe access both q [q] = true) ∧
    Decodes physical character (fun _ => True) id ∧ ¬ access scientist true = true := by
  refine ⟨?_,ambiguity _ _,?_, ability_contrast.1, by decide⟩
  · intro q
    cases q <;> decide
  · intro q
    cases q <;> rfl

end Comparison

end Philosophy.Arguments.Bat
end
