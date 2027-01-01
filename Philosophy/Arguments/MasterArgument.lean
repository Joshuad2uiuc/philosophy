module

public import Philosophy.Arguments.MasterArgument.Readings
public import Philosophy.Arguments.MasterArgument.Comparison

/-!
# Berkeley — The Master Argument

Require an act of attention to the particular in the given situation, counting recognition from
a learned sign when exercised there.
-/

@[expose] public section
namespace Philosophy.Arguments.MasterArgument

namespace Revision
open Comparison

open Mode Target Agent
-- old describes the evidence expressible in the inherited vocabulary.
-- Patterns on the picture are supplied separately from tree reports.
structure Impression where
  location : Nat
  viewer : Agent
  pattern : Nat
structure Recall where
  viewer : Agent
  pattern : Nat
  subject : Nat
  used : Bool

def notices (i : Impression) (r : Recall) :=
  i.viewer == r.viewer && i.pattern == r.pattern && r.used

def additional (here oak : Nat) (seen : List Impression) (links : List Recall) :=
  seen.flatMap fun i => links.filterMap fun r =>
    if notices i r && r.subject == oak then
      some (Evidence.mk (i.location == here) i.viewer tree thought)
    else none

def presentTo (old : List Evidence) (here oak : Nat) (who : Agent)
    (seen : List Impression) (links : List Recall) :=
  supports typed (old ++ additional here oak seen links) tree (some who)

theorem actual (old : List Evidence) (here oak : Nat) (who : Agent)
    (seen : List Impression) (links : List Recall) :
    presentTo old here oak who seen links = true ↔
    supports typed old tree (some who) = true ∨
      ∃ i ∈ seen, ∃ r ∈ links, i.location = here ∧ i.viewer = who ∧
        r.viewer = who ∧ i.pattern = r.pattern ∧ r.used = true ∧ r.subject = oak := by
  simp [presentTo,supports,additional,List.any_append,notices,typed]
  grind

theorem no_new_sensation (old : List Evidence) (here oak : Nat) (who : Option Agent)
    (seen : List Impression) (links : List Recall) (what : Target) :
    supports typed (old ++ additional here oak seen links) what who true =
    supports typed old what who true := by
  apply Bool.eq_iff_iff.mpr
  simp [supports,additional,typed]
  grind

theorem no_memory (old : List Evidence) (here oak : Nat) (who : Agent)
    (seen : List Impression) :
    presentTo old here oak who seen [] = supports typed old tree (some who) := by
  apply Bool.eq_iff_iff.mpr
  simp [actual]

def painting : List Impression := [⟨0,visitor,17⟩]
def acquaintance : List Recall := [⟨visitor,17,4,true⟩]
def novice : List Recall := []
def knowledge : List Evidence := [⟨true,visitor,kind,knows⟩]

theorem inherited :
    supports typed knowledge tree (some visitor) = false ∧
    supports passive knowledge tree (some visitor) = false ∧
    supports typed knowledge kind (some visitor) = true := by decide

theorem contrast :
    presentTo knowledge 0 4 visitor painting acquaintance = true ∧
    presentTo knowledge 0 4 visitor painting novice = false ∧
    presentTo knowledge 0 5 visitor painting acquaintance = false ∧
    presentTo knowledge 1 4 visitor painting acquaintance = false ∧
    presentTo knowledge 0 4 visitor painting [⟨visitor,17,4,false⟩] = false ∧
    presentTo knowledge 0 4 visitor painting [⟨author,17,4,true⟩] = false ∧
    presentTo knowledge 0 4 visitor painting [⟨visitor,9,4,true⟩] = false ∧
    supports typed (knowledge ++ additional 0 4 painting acquaintance) tree (some visitor) true
      = false := by decide

def prior (old : List Evidence) (here oak : Nat) (who : Option Agent)
    (seen : List Impression) (what : Target) (sense : Bool) :=
  supports typed (old ++ additional here oak seen []) what who sense

theorem unchanged (old : List Evidence) (here oak : Nat) (who : Option Agent)
    (seen : List Impression) (what : Target) (sense : Bool) :
    prior old here oak who seen what sense = true ↔ answers typed old what who sense := by
  rw [← Comparison.exact]
  have e : additional here oak seen [] = [] := by
    induction seen with
    | nil => rfl
    | cons x xs ih => exact ih
  simp [prior,e]

theorem list :
    tests typed = [false,true,true,false,false,true,true,false] ∧
    tests passive = [false,true,false,false,false,true,false,false] := ⟨distinction,sensation⟩

-- A memory use must refer to an occurrence of viewing. Matching a visible
-- pattern alone can confuse two occasions in different settings.
structure Use where
  time : Nat
  report : Recall

def during (here : Nat) (uses : List Use) :=
  (uses.filter (fun u => u.time == here)).map Use.report
def onOccasion (old : List Evidence) (here oak : Nat) (who : Agent)
    (seen : List Impression) (uses : List Use) :=
  presentTo old here oak who seen (during here uses)

theorem repeated :
    let both := painting ++ [Impression.mk 1 visitor 17]
    let uses := [Use.mk 0 ⟨visitor,17,4,true⟩]
    presentTo knowledge 1 4 visitor both acquaintance = true ∧
    onOccasion knowledge 1 4 visitor both uses = false ∧
    onOccasion knowledge 0 4 visitor both uses = true ∧
    onOccasion knowledge 0 4 visitor both [] = false := by decide

theorem localized (old : List Evidence) (here oak : Nat) (who : Agent)
    (seen : List Impression) (links : List Recall) :
    onOccasion old here oak who seen (links.map (Use.mk here)) =
      presentTo old here oak who seen links := by
  have same : during here (links.map (Use.mk here)) = links := by
    induction links with
    | nil => rfl
    | cons q qs ih => simp [during] at *; exact ih
  rw [onOccasion,same]

structure Mention where
  place : Nat
  oak : Nat
  who : Agent
  how : Mode

def existing (here oak : Nat) (records : List Mention) :=
  records.filterMap fun m =>
    if m.place == here && m.oak == oak then some (Evidence.mk true m.who tree m.how) else none

def ledger (here oak : Nat) (who : Agent) (records : List Mention)
    (seen : List Impression) (uses : List Use) :=
  onOccasion (existing here oak records) here oak who seen uses

theorem tracked (here oak : Nat) (who : Agent) (records : List Mention)
    (seen : List Impression) (uses : List Use) :
    ledger here oak who records seen uses = true ↔
      (∃ m ∈ records, m.place = here ∧ m.oak = oak ∧ m.who = who ∧ m.how ≠ causes) ∨
      ∃ i ∈ seen, ∃ u ∈ uses, i.location = here ∧ u.time = here ∧ i.viewer = who ∧
        u.report.viewer = who ∧ i.pattern = u.report.pattern ∧
        u.report.used = true ∧ u.report.subject = oak := by
  rw [ledger,onOccasion,actual]
  simp [existing,during,supports,typed]
  grind

def visits := painting ++ [Impression.mk 1 visitor 17]
def remembers (t oak : Nat) : List Use := [⟨t,⟨visitor,17,oak,true⟩⟩]

theorem chronology (t : Nat) :
    ledger 0 4 visitor [] visits (remembers t 4) = true ↔ t = 0 := by
  simp [tracked,visits,painting,remembers]

theorem controls :
    ledger 1 4 visitor [] visits (remembers 1 4) = true ∧
    ledger 0 4 visitor [] visits (remembers 1 4) = false ∧
    ledger 1 4 visitor [] visits (remembers 0 4) = false ∧
    ledger 0 4 visitor [] visits (remembers 0 4) = true ∧
    ledger 0 4 visitor [⟨1,4,visitor,knows⟩,⟨0,5,visitor,knows⟩] visits [] = false ∧
    ledger 0 4 visitor [⟨0,4,visitor,knows⟩] visits [] = true ∧
    ledger 0 4 visitor [] visits [] = false := by decide

def correct (sitter : Nat) (target : Nat) :=
  ledger 0 target visitor [] painting (remembers 0 5) = true ∧ target = sitter

theorem confused :
    ledger 0 5 visitor [] painting (remembers 0 5) = true ∧
    ledger 0 4 visitor [] painting (remembers 0 5) = false ∧
    ¬ correct 4 5 ∧ correct 5 5 :=
  ⟨rfl,rfl,fun h => (by decide : (5:Nat) ≠ 4) h.2,rfl,rfl⟩

end Revision

end Philosophy.Arguments.MasterArgument
end
