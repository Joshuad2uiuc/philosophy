module

public import Philosophy.Arguments.Incompleteness.Readings
public import Philosophy.Arguments.Incompleteness.Comparison

/-!
# Gödel — Incompleteness

Track which proof predicate a denial concerns and justify transport of possible failures.
-/

@[expose] public section
namespace Philosophy.Arguments.Incompleteness

namespace Revision
open Comparison
open Reconstruction

def fails (d : Dossier) (i : Nat) := ∃ c, ¬d.check c i
def carries (d e : Dossier) := ∀ i, fails d i → fails e i
def equivalent (d e : Dossier) := ∀ i, fails d i ↔ fails e i
def eligible (d e : Dossier) := sentence e ∧ carries d e

theorem inherited {e : Dossier} (h : sentence e) : sentence e ∧ serial e :=
  ⟨h,(Comparison.direct h).2.1⟩

theorem transfer {d e : Dossier} (h : eligible d e) : sentence d := by
  intro i c
  apply Classical.byContradiction
  intro p
  obtain ⟨b,hb⟩ := h.2 i ⟨c,p⟩
  exact hb (h.1 i b)

theorem recoded {d e : Dossier} (h : equivalent d e) (s : sentence e) :
    eligible d e ∧ sentence d := by
  have k : eligible d e := ⟨s,fun i => (h i).mp⟩
  exact ⟨k,transfer k⟩

def filtered (d : Dossier) (opposite : Code → Nat → Prop) (rank : Code → Nat) :
    Dossier :=
  { d with check := fun c i =>
      d.check c i ∨ ∃ b, rank b ≤ rank c ∧ opposite b i }
def alt := filtered (model True) (fun b _ => b = some 0) (fun c => c.getD 1)

theorem blocked :
    (∀ n i, (model True).check (some n) i ↔ alt.check (some n) i) ∧
    sentence alt ∧ serial alt ∧ ¬eligible (model True) alt ∧ ¬sentence (model True) := by
  have s : sentence alt := fun _ _ => .inr ⟨some 0,Nat.zero_le _,rfl⟩
  have bad := (Comparison.identified True).2
  exact ⟨fun n i => ⟨fun _ => s i _,fun _ => (Comparison.standard _).2.1 n i⟩,
    s,(inherited s).2,fun h => bad (transfer h),bad⟩

theorem same (d : Dossier) : eligible d d ↔ sentence d :=
  ⟨And.left,fun s => ⟨s,fun _ => id⟩⟩

theorem original {S : Type} {T : System S} {g : S} {d e : Dossier}
    (bridge : sentence d ↔ T.proves T.con)
    (h1 : T.H1) (h2 : T.H2) (h3 : T.H3) (fix : T.Fixed g T.bottom)
    (h : eligible d e) : T.proves g ∧ ¬ T.Consistent := by
  have a := Comparison.return_to_step d bridge h1 h2 h3 fix
  exact ⟨a.1 (transfer h),fun k => (a.2.mpr k) (transfer h)⟩

def rename (d : Dossier) (f : Code → Code) : Dossier :=
  ⟨fun c => d.check (f c),fun c => d.proof (f c)⟩

theorem reindex (d : Dossier) (f : Code → Code) (onto : ∀ c, ∃ b, f b = c) :
    equivalent d (rename d f) := by
  intro i
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨b,rfl⟩ := onto c
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨f b,h⟩

theorem converse :
    carries alt (model True) ∧ ¬carries (model True) alt := by
  have h := blocked.2.1
  exact ⟨fun i ⟨c,k⟩ => False.elim (k (h i _)),fun k => blocked.2.2.2.1 ⟨h,k⟩⟩

def swap : Code → Code
  | some 0 => some 1
  | some 1 => some 0
  | c => c

theorem interchange (d : Dossier) :
    equivalent d (rename d swap) ∧ swap (some 0) ≠ some 0 := by
  refine ⟨reindex d swap ?_,by decide⟩
  intro c
  refine ⟨swap c,?_⟩
  match c with
  | none | some 0 | some 1 | some (_+2) => rfl

def screened (k : Nat) := filtered (model True) (fun b _ => b = some k) (fun c => c.getD 1)
theorem order (k : Nat) : sentence (screened k) ↔ k ≤ 1 := by
  constructor
  · intro s
    have missed : ∃ i, ¬(model True).check none i := by
      apply Classical.byContradiction
      intro h
      apply (Comparison.identified _).2
      intro i c
      cases c with
      | none => exact Classical.byContradiction (fun n => h ⟨i,n⟩)
      | some n => exact (Comparison.standard True).2.1 n i
    obtain ⟨i,hi⟩ := missed
    obtain ⟨_,a,rfl⟩ := (s i none).resolve_left hi
    exact a
  · intro h i c
    cases c with
    | none => exact .inr ⟨some k,h,rfl⟩
    | some n => exact .inl ((Comparison.standard _).2.1 n i)

end Revision

end Philosophy.Arguments.Incompleteness
end
