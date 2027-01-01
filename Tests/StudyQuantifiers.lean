module

import Philosophy.Logic.Studies.Quantifiers

open Philosophy.Logic.Studies.Quantifiers

/-- A uniform lower bound makes the bound available separately at every input. -/
example :
    let m := ordinary (fun _ : Unit => 0) (fun _ : Unit => fun x y : Nat => y ≤ x)
    holds m (fun _ => 0) (individual () () ()) := by
  apply share (fun _ : Unit => 0) (fun _ : Unit => fun x y : Nat => y ≤ x)
    (fun _ => 0) ()
  exact ⟨0, trivial, fun x _ => Nat.zero_le x⟩

/-- Names can fail while actual objects remain available for quantification. -/
example :
    let m := negative (fun b : Bool => if b then some 7 else none)
      (fun _ : Unit => @Eq Nat)
    instantiates m (fun _ => some 0) true ∧ ¬ instantiates m (fun _ => some 0) false := by
  simp [negativeRule]

/-- A student and adviser in distinct sorts can satisfy a relation across sorts. -/
example :
    let n := fun _ : Unit => false
    let r := fun _ : Unit => fun x y : Bool => x ≠ y
    let q := fun s x : Bool => x = s
    holds (ordinary n (enrich q r)) (fun _ => false) (relativize (individual false true ())) := by
  dsimp only
  rw [relativize_correct]
  intro x hx
  exact ⟨true, rfl, fun he => Bool.false_ne_true (Eq.trans (Eq.symm hx) he)⟩
