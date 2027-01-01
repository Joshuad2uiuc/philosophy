module

public import Philosophy.Arguments.SeaBattle.Reconstruction

/-!
# Aristotle — Tomorrow’s sea battle

Does an opposed pair have a true member at this assessment, and can its truth establish
antecedent necessity?
-/

@[expose] public section
namespace Philosophy.Arguments.SeaBattle

namespace Comparison

open Reconstruction

inductive Rule where | original | course | assess
open Rule

variable {H S : Type} (s : Record H S) (d a : Nat) (h : H) (p : Event H)

-- The event carries its target date independently of both indices.
def read : Rule → Standard H
  | original => Super s d p
  | course => Along p
  | assess => Super s (max d a) p

theorem alternatives (split : Split s d h p) :
    Box s d h (fun k => p k = true ∨ p k = false) ∧ ¬ Decided s d h p :=
  ⟨scope s d h p,(open_iff s d h p).mp split⟩

theorem accurate (r : Rule) (k : H) (b : Bool) (t : read s d a p r k b) : p k = b := by
  cases r
  · exact t k (self s _ k)
  · exact t
  · exact t k (self s _ k)

theorem verdict (later : d ≤ a) (split : Split s d h p)
    (r : Rule) :
    Bivalent (read s d a p r) h ↔
    r = course ∨ (r = assess ∧ Decided s a h p) := by
  have openThen := (open_iff s d h p).mp split
  cases r
  · simpa [read, (super_laws s d h p).2.2] using openThen
  · exact iff_of_true ((along_laws p).2 h) (Or.inl rfl)
  · simp [read,Nat.max_eq_right later,(super_laws s a h p).2.2]

theorem early (split : Split s d h p) (r : Rule) :
    Bivalent (read s d d p r) h ↔ r = course := by
  rw [verdict s d d h p (by omega) split]
  simp [(open_iff s d h p).mp split]

theorem agreed (r : Rule) (yes : Settled s d h p true) :
    read s d d p r h true := by
  cases r
  · exact yes
  · exact yes h (self _ _ _)
  · simp [read]
    exact yes

theorem later_battle (later : d ≤ a) (split : Split s d h p)
    (now : Settled s a h p true) (r : Rule) :
    (read s d a p r h true ↔ r ≠ original) ∧
    (read s d d p r h true ↔ r = course) ∧
    ¬ Settled s d h p true := by
  have no : ¬ Settled s d h p true := fun e => (alternatives _ _ _ _ split).2 (Or.inl e)
  have yes := now h (self s a h)
  cases r <;> simp [read,Super,Along,no,yes,now,Nat.max_eq_right later]

theorem later_calm (now : Settled s a h p false) (r : Rule) :
    ¬ read s d a p r h true := by
  intro x
  have wrong := (accurate s d a p r h _ x).symm.trans (now h (self s a h))
  contradiction

theorem partial_report (later : d ≤ a) (still : Split s a h p) (r : Rule) :
    Bivalent (read s d a p r) h ↔ r = course := by
  have before : Split s d h p := by
    obtain ⟨⟨u,x,y⟩,⟨v,z,w⟩⟩ := still
    exact ⟨⟨u,earlier s d h later x,y⟩,⟨v,earlier s d h later z,w⟩⟩
  rw [verdict s d a h p later before]
  simp [(open_iff s a h p).mp still]

-- The fatalist would need invariance at issuance, not at assessment.
theorem shift (le : d ≤ a) :
    Fixed s d h (read s d a p assess) ↔ (Decided s a h p → Decided s d h p) := by
  have latest : Bivalent (read s d a p assess) h ↔ Decided s a h p := by
    rw [read,Nat.max_eq_right le]
    exact Iff.rfl
  constructor
  · intro fixed endVerdict
    exact (fatalist s d h p).mp ⟨_,accurate _ _ _ _ _,fixed,latest.mpr endVerdict⟩
  · intro test k close b v
    have known : Decided s d h p := by
      apply test
      apply latest.mp
      cases b
      · exact Or.inr v
      · exact Or.inl v
    have eq := (decided_iff s d h p).mp known
    intro j hj
    have originalClose := earlier s d k (Nat.le_max_left d a) hj
    exact (eq j (fun i l => (close i l).trans (originalClose i l))).trans
      (accurate s d a p assess h b v)

abbrev Hx := Bool × Bool
def record (x : Hx) (i : Nat) : Bool :=
  match i with
  | 0 => true
  | 1 => x.1
  | _ => x.2

theorem staged (b : Bool) :
    Split record 0 (true,b) Prod.snd ∧
    (∃ k, Together record 0 (true,b) k ∧ ¬ Together record 1 (true,b) k) ∧
    Split record 1 (true,b) Prod.snd ∧
    Settled record 2 (true,b) Prod.snd b ∧
    Settled record 0 (true,b) (fun _ => true) true := by
  have same (y : Bool) : Together record 1 (true,b) (true,y) := by
    intro i bound
    match i with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  refine ⟨⟨⟨(true,true),earlier _ _ _ (by decide) (same true),rfl⟩,
    ⟨(true,false),earlier _ _ _ (by decide) (same false),rfl⟩⟩,?_,
    ⟨⟨(true,true),same true,rfl⟩,⟨(true,false),same false,rfl⟩⟩,
    fun k hk => (hk 2 (by decide)).symm, fun _ _ => rfl⟩
  refine ⟨(false,b),?_,?_⟩
  · intro i hi
    have : i = 0 := by omega
    rw [this]
    rfl
  · intro h
    have bad := h 1 (by decide)
    contradiction

theorem overlap (le : d ≤ a) (b : Bool) :
    read s d a p assess h b ↔
      ∀ k, Together s d h k → Together s a h k → p k = b := by
  rw [read,Nat.max_eq_right le]
  exact ⟨fun hv k _ ha => hv k ha,fun f k ha => f k (earlier s d _ le ha) ha⟩

theorem preserved {next : Nat} (le : a ≤ next) (b : Bool)
    (atA : read s d a p assess h b) :
    read s d next p assess h b ∧ ¬ read s d next p assess h (!b) := by
  have lasting : read s d next p assess h b :=
    persists s (max d a) h p b (u := max d next) (by omega) atA
  refine ⟨lasting,?_⟩
  intro opposite
  have impossible := (accurate _ _ _ _ _ _ _ lasting).symm.trans
    (accurate _ _ _ _ _ _ _ opposite)
  cases b <;> contradiction

def asym (x : Hx) := x.1 || x.2

theorem uneven :
    let v := read record 0 1 asym assess
    Together record 0 (false,false) (true,false) ∧
    ¬ Bivalent v (false,false) ∧ Fixed record 0 (false,false) v ∧
    v (true,false) true ∧ ¬ Fixed record 0 (true,false) v := by
  intro v
  have joint : Together record 0 (false,false) (true,false) := by
    intro i hi
    have : i = 0 := by omega
    rw [this]
    rfl
  have alt : Together record 1 (false,false) (false,true) := by
    intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | n + 2 => omega
  have gap : ¬ Bivalent v (false,false) := by
    rintro (y|n)
    · have bad := y _ (self _ _ _)
      contradiction
    · have bad := n _ alt
      contradiction
  have yes : v (true,false) true := by
    intro k hk
    have good : true = k.1 := hk 1 (by decide)
    simp [asym,← good]
  refine ⟨joint,gap,?_,yes,?_⟩
  · intro k _ b e
    exact False.elim (gap (by cases b; exact Or.inr e; exact Or.inl e))
  · intro forced
    exact gap (Or.inl (forced _ (fun i hi => (joint i hi).symm) true yes))

end Comparison

end Philosophy.Arguments.SeaBattle
end
