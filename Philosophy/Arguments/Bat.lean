module

public import Philosophy.Arguments.Bat.Readings
public import Philosophy.Arguments.Bat.Comparison

/-!
# Nagel — What is it like to be a bat?

Apply the older rule to the quality. To retain Fred as the first-person subject too, every live
center must be Fred.
-/

@[expose] public section
namespace Philosophy.Arguments.Bat

namespace Revision

open Comparison

structure Scene where
  center : Bool
  fredSees : Bool
  colleagueSees : Bool

def color (who : Bool) (s : Scene) := if who then s.fredSees else s.colleagueSees

def carry (g : Reading) (r : Reader) (q who : Bool) (ss : List Scene) (_inside : Bool) :=
  ascribe g r q (ss.map (color who))

def transfer (g : Reading) (r : Reader) (q who : Bool) (ss : List Scene) (inside : Bool) :=
  carry g r q who ss inside && (!inside || ss.all (fun s => s.center == who))

def trained : Reader := {keeps with current := sample true}
def here (who : Bool) : Scene := ⟨who,true,true⟩

def test (f : Reading → Reader → Bool → Bool → List Scene → Bool → Bool) (g : Reading) :=
  (f g trained true true [here false] false, f g trained true true [here false] true)

theorem repertoire : test carry skills = (true,true) := by decide
theorem retention : test carry access = (true,true) := by decide
theorem revision : test transfer access = (true,false) ∧
    test transfer skills = (true,false) ∧
    (∀ i, transfer access trained true i [here i] true = true) := by
  exact ⟨by decide, by decide, by intro i; cases i <;> decide⟩

theorem factive (g : Reading) (r : Reader) (q who : Bool) (ss : List Scene)
    (s : Scene) (h : s ∈ ss) (ok : transfer g r q who ss true = true) :
    s.center = who ∧ color who s = q := by
  simp [transfer,carry,ascribe,List.all_eq_true] at ok
  grind

theorem preserves (g : Reading) (r : Reader) (q who : Bool) (ss : List Scene) :
    transfer g r q who ss false = ascribe g r q (ss.map (color who)) := by
  simp [transfer,carry]

def uncenter (bs : List Bool) := bs.map (fun q => (⟨false,q,q⟩ : Scene))

theorem lift_options (g : Reading) (r : Reader) (q : Bool) (bs : List Bool) :
    transfer g r q true (uncenter bs) false = ascribe g r q bs := by
  rw [preserves]
  simp [uncenter, Function.comp_def,color]

theorem restores :
    localTests access = (false,true,false,true) ∧
    (transfer access first true true (uncenter [true]) false,
     transfer access keeps true true (uncenter [true,false]) false,
     transfer access keeps true true (uncenter [true]) false) = (true,false,true) := by
  simp only [lift_options]
  exact Comparison.history_result

def myColor (r : Reader) (q : Bool) (ss : List Scene) :=
  ascribe access r q (ss.map (fun s => color s.center s))

def openSeats := [here false, here true]
def switched : List Scene := [⟨false,false,true⟩,⟨true,true,false⟩]

theorem recognition :
    myColor trained true openSeats = true ∧
    myColor trained true switched = true ∧
    (∀ i, transfer access trained true i openSeats false = true ∧
      transfer access trained true i openSeats true = false ∧
      transfer access trained true i switched false = false) := by
  refine ⟨by decide, by decide, ?_⟩
  intro i
  cases i <;> decide

theorem fixed (g : Reading) (r : Reader) (q who : Bool) (ss : List Scene)
    (same : ∀ s ∈ ss, s.center = who) :
    transfer g r q who ss true = ascribe g r q (ss.map (fun s => color s.center s)) := by
  have he : ss.map (color who) = ss.map (fun s => color s.center s) := by
    apply List.map_congr_left
    intro s h
    simp [same s h]
  simp [transfer,carry,he,List.all_eq_true]
  exact fun _ => same

end Revision

end Philosophy.Arguments.Bat
end
