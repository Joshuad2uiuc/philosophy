module

public import Philosophy.Arguments.FunctionArgument.Readings
public import Philosophy.Arguments.FunctionArgument.Comparison

/-!
# Aristotle — The function argument

An activity can be shared in its effects and distinctive in its rational exercise.
-/

@[expose] public section
namespace Philosophy.Arguments.FunctionArgument

namespace Revision
open Comparison

inductive Way | natural | receptive | deliberative deriving DecidableEq
open Way
structure Practice where
  broad : Power
  human : Way → Bool
  plant : Way → Bool
  animal : Way → Bool
  god : Way → Bool
def activity (x : Practice) (w : Way) : Power :=
  {x.broad with
    humanUse := x.broad.humanUse && x.human w
    plants := x.broad.plants && x.plant w
    animals := x.broad.animals && x.animal w
    divine := x.broad.divine && x.god w}
def applies (x : Practice) (w : Way) := admissible organizing (activity x w)

def foresight (also : Bool) : Practice :=
  ⟨⟨true,false,true,false,true,true⟩,fun _ => true,fun _ => false,
   fun w => decide (w = natural) || also,fun _ => false⟩
theorem inherited (also : Bool) :
    ¬admissible terrestrial (foresight also).broad ∧
    ¬admissible organizing (foresight also).broad := by
  simp [admissible,foresight]
theorem comparison (also : Bool) (w : Way) :
    applies (foresight also) w ↔ w ≠ natural ∧ also = false := by
  simp [applies,activity,admissible,foresight,organizing]
theorem examples :
    applies (foresight false) deliberative ∧
    ¬applies (foresight false) natural ∧
    ¬applies (foresight true) deliberative := by
  simp [comparison]
def commonWay (p : Power) : Practice :=
  ⟨p,fun _ => true,fun _ => true,fun _ => true,fun _ => true⟩
theorem embed (p : Power) (w : Way) : activity (commonWay p) w = p := by
  simp [activity,commonWay]
theorem recovery (p : Power) (w : Way) :
    applies (commonWay p) w ↔ admissible organizing p := by
  rw [applies,embed]
theorem earlier :
    ¬ food organizing ∧ ¬ sight organizing ∧ reasonLife organizing ∧
    ¬ sole organizing ∧ ¬ craft organizing ∧ eligible organizing .practical ∧
    eligible organizing .speculative ∧ ¬ superior organizing := third

def animalGuided : Practice :=
  {foresight false with animal := fun w => decide (w ≠ deliberative)}
theorem receptive_only :
    applies (foresight false) receptive ∧
    (foresight false).broad = animalGuided.broad ∧
    ¬applies animalGuided receptive ∧ applies animalGuided deliberative := by
  simp [applies,activity,admissible,organizing,foresight,animalGuided]
theorem whole_life (w : Way) (e m : Bool) :
    applies (commonWay (combine (abilities true .speculative)
      (abilities true .practical) e m)) w ↔ e = true ∧ m = true := by
  rw [recovery,joined]
  simp [organizing]

def humanOnly : Practice := {foresight false with broad := ⟨true,false,false,false,true,true⟩, animal := fun _ => false}
def reasoned (x : Practice) (w : Way) := w ≠ natural ∧ applies x w
theorem extra :
    applies humanOnly natural ∧ ¬reasoned humanOnly natural ∧
    reasoned (foresight false) deliberative ∧ ¬reasoned (foresight false) natural ∧
    reasoned (foresight false) receptive := by
  simp [reasoned,comparison]
  simp [applies,humanOnly,activity,organizing,admissible,foresight]
theorem scope (p : Power) :
    (reasoned (commonWay p) receptive ↔ admissible organizing p) ∧
    (reasoned (commonWay p) deliberative ↔ admissible organizing p) := by
  simp [reasoned,recovery]

end Revision

end Philosophy.Arguments.FunctionArgument
end
