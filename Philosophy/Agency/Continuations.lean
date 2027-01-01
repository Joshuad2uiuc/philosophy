module

public import Philosophy.Agency.Expression

/-!
# Which of the six tracks extend this past?

An executable version of List’s accessibility test (2014, §4, Figures
1–2). Compare every observation through the selected time, including
the observation at that time. The membership theorem relates the
calculation to the same past used in the modal proofs.
-/

@[expose] public section
namespace Philosophy.Agency.Continuations

open Philosophy.Agency.Histories
open Philosophy.Agency.List
open Track

variable {H X : Type} {n : Nat} [DecidableEq X]

/-- Keep matching indices in their original order. The reference h
need not itself occur among the candidates. -/
def matching (candidates : List H) (run : H → Path n X) (t : Fin n) (h : H) : List H :=
  candidates.filter fun k => decide (∀ s : Fin n, s ≤ t → run k s = run h s)

theorem mem_matching (candidates : List H) (run : H → Path n X) (t : Fin n) (h k : H) :
    k ∈ matching candidates run t h ↔ k ∈ candidates ∧ past t (run k) = past t (run h) := by
  rw [matching, List.mem_filter, decide_eq_true_eq]
  apply and_congr_right
  intro _
  exact ⟨fun e => funext fun s => e s.val s.property,
    fun e s hs => congrFun e ⟨s, hs⟩⟩

def tracks : List Track := [h1, h2, h3, h4, h5, h6]

theorem mem_tracks (k : Track) : k ∈ tracks := by
  cases k <;> decide

def physicalAt (t : Time) (h : Track) : List Track := matching tracks physical t h

def agentialAt (e : Endpoint) (t : Time) (h : Track) : List Track :=
  matching tracks (agential e) t h

theorem mem_physical (t : Time) (h k : Track) :
    k ∈ physicalAt t h ↔ past t (physical k) = past t (physical h) := by
  rw [physicalAt, mem_matching, and_iff_right (mem_tracks k)]

theorem mem_agential (e : Endpoint) (t : Time) (h k : Track) :
    k ∈ agentialAt e t h ↔ past t (agential e k) = past t (agential e h) := by
  rw [agentialAt, mem_matching, and_iff_right (mem_tracks k)]

/-- A matching physical path has the same index even at the first time. -/
theorem physical_iff (t : Time) (h k : Track) : k ∈ physicalAt t h ↔ k = h := by
  rw [mem_physical]
  constructor
  · intro e
    exact congrArg Prod.fst (congrFun (physical_determinism t k h e) t1)
  · rintro rfl
    rfl

/-- On the right of the diagram, the three common initial observations
leave three options. The fourth observation rules out h6, and the fifth
distinguishes h4 from h5. -/
theorem fourth_track (e : Endpoint) :
    agentialAt e t3 h4 = [h4, h5, h6] ∧
    agentialAt e t4 h4 = [h4, h5] ∧
    agentialAt e t5 h4 = [h4] := by
  exact ⟨rfl, rfl, rfl⟩

/-- Filling in the dashed endpoint never changes which tracks can
continue a selected past. The reconstructed location can still differ. -/
theorem endpoint_irrelevant (e : Endpoint) (t : Time) (h : Track) :
    agentialAt e t h = agentialAt none t h := by
  cases e with
  | none => rfl
  | some c => cases h <;> cases c <;> decide +revert

end Philosophy.Agency.Continuations
end
