module

public import Philosophy.Arguments.Grue.Reconstruction

/-!
# Goodman — Grue

When does a positive instance license projecting the specified law despite its rivals?
-/

@[expose] public section
namespace Philosophy.Arguments.Grue

namespace Comparison

structure Law where
  left : Nat
  right : Nat
  positive : Bool := true
  refuted : Bool := false
  pending : Bool := true
  tag : Nat := 0
  deriving DecidableEq

def eligible (a : Law) : Bool := a.positive && !a.refuted && a.pending
def better (a b : Law) : Bool :=
  a.left ≥ b.left && a.right ≥ b.right && (a.left > b.left || a.right > b.right)

structure Field where
  laws : List Law
  clash : Law → Law → Bool

def rivals (s : Field) (a : Law) :=
  s.laws.filter fun b => eligible b && s.clash a b

def up (s : Field) (a : Law) :=
  (rivals s a).filter fun b => better b a

def lost (s : Field) (a : Law) :=
  (up s a).any fun b => (up s b).isEmpty

def weak (s : Field) (a : Law) := eligible a && !lost s a
def clear (s : Field) (a : Law) := eligible a && (rivals s a).all (lost s)

theorem refines (s : Field) (a : Law) (h : clear s a = true) :
    weak s a = true := by
  simp only [clear, Bool.and_eq_true, List.all_eq_true] at h
  simp only [weak, h.left, Bool.true_and, Bool.not_eq_true']
  cases e : lost s a
  · rfl
  unfold lost at e
  obtain ⟨b,hb,empty⟩ := List.any_eq_true.mp e
  have dead := h.right b (List.mem_filter.mp hb).1
  simp at empty
  simp [lost, empty] at dead

theorem coherence (s : Field) (a b : Law) (hb : b ∈ s.laws)
    (e : s.clash a b = true) (h : clear s a = true) : clear s b = false := by
  cases f : clear s b
  · rfl
  have live := refines s b f
  simp only [clear, Bool.and_eq_true, List.all_eq_true] at h
  simp only [weak, Bool.and_eq_true, Bool.not_eq_true'] at live
  have dead := h.right b (List.mem_filter.mpr ⟨hb, by simp [live.1, e]⟩)
  simp [live.2] at dead

def plain (n : Nat) : Law := {left := 1, right := n}
def path (xs : List Law) : Field := ⟨xs, fun a b =>
  decide (a.right + 1 = b.right ∨ b.right + 1 = a.right)⟩

def pair (a b : Law) : Field := ⟨[a,b], fun i j => i != j⟩
def yes (s : Field) (a : Law) := (weak s a, clear s a)

def single := path [plain 0]
def spent : Law := {plain 0 with pending := false}
def chain (n : Nat) := path ((List.range n).map plain)
def rival : Law := {plain 0 with tag := 1}
def standing (x : Nat) := pair (plain x) rival

theorem first :
    yes single (plain 0) = (true,true) ∧
    yes (path [spent]) spent = (false,false) ∧
    yes (standing 1) rival = (false,false) ∧
    yes (standing 1) (plain 1) = (true,true) ∧
    yes (standing 0) (plain 0) = (true,false) ∧
    yes (standing 0) rival = (true,false) := by decide

theorem depth :
    yes (chain 3) (plain 0) = (true,true) ∧
    yes (chain 4) (plain 0) = (true,false) ∧
    yes (chain 5) (plain 0) = (true,false) := by decide

open Reconstruction

def marked (i : Bool) := !i

theorem instance_pair :
    Supports marked green green ∧ Supports marked green (recode marked green) ∧
    green true ≠ recode marked green true := by
  have h : Supports marked green green := ⟨⟨false, rfl⟩, fun _ _ => rfl⟩
  exact ⟨h, (equal_fit _ _).mp h, (disagree_iff _ _ _).mpr rfl⟩

/-- Search ascending paths. Reject a chord to a non-neighbor.
    Maximality at the top means no stronger eligible rival. -/
def climb (s : Field) : Nat → List Law → Law → Bool → Bool
  | 0, _, _, _ => false
  | n+1, past, a, even =>
    if (up s a).isEmpty then even
    else (up s a).any fun b =>
      !(past.any (s.clash b)) && climb s n (a::past) b (!even)

def barred (s : Field) (a : Law) := climb s s.laws.length [] a false
def survives (s : Field) : Nat → Law → Bool
  | 0, _ => false
  | n+1, a => eligible a && !((up s a).any (survives s n))

def live (s : Field) (a : Law) := eligible a && !barred s a
def allOut (s : Field) (a : Law) := (rivals s a).all (barred s)
def revised (s : Field) (a : Law) := live s a && allOut s a
def stable (s : Field) (a : Law) :=
  survives s s.laws.length a && !((rivals s a).any (survives s s.laws.length))

theorem exclusive (s : Field) (a b : Law) (hb : b ∈ s.laws)
    (e : s.clash a b = true) (h : revised s a = true) : revised s b = false := by
  cases f : revised s b
  · rfl
  simp only [revised, live, allOut, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true'] at h f
  have dead := h.2 b (List.mem_filter.mpr ⟨hb, by simp [f.1.1, e]⟩)
  simp [f.1.2] at dead

def later (s : Field) (a : Law) := (revised s a, live s a, stable s a)

theorem short :
    later single (plain 0) = (true,true,true) ∧
    later (path [spent]) spent = (false,false,false) ∧
    later (standing 1) rival = (false,false,false) ∧
    later (standing 1) (plain 1) = (true,true,true) ∧
    later (standing 0) (plain 0) = (false,true,false) ∧
    later (standing 0) rival = (false,true,false) := by decide

theorem lengths :
    later (chain 3) (plain 0) = (true,true,true) ∧
    later (chain 4) (plain 0) = (false,false,false) ∧
    later (chain 5) (plain 0) = (true,true,true) := by decide

def fork : Field := ⟨(chain 5).laws, fun a b =>
  (max a.right b.right < 4 && (chain 4).clash a b) ||
  (min a.right b.right == 1 && max a.right b.right == 4)⟩

theorem ambivalent :
    allOut fork (plain 0) = true ∧ barred fork (plain 0) = true ∧
    later fork (plain 0) = (false,false,true) := by decide

/-- In the two-bird sample the only observation is the first raven.
    Both codings mark it black precisely when the recorded bit is true. -/
def report (n : Nat) (bit : Bool) : Law :=
  {plain n with positive := bit, refuted := !bit}
def birds (n : Nat) (bit : Bool) :=
  let a := report n bit
  let s := pair a {rival with positive := bit, refuted := !bit}
  (yes s a, later s a)

theorem support_use :
    birds 0 true = ((true,false),false,true,false) ∧
    birds 1 true = ((true,true),true,true,true) ∧
    birds 1 false = ((false,false),false,false,false) ∧
    birds 0 false = ((false,false),false,false,false) := by decide

end Comparison

end Philosophy.Arguments.Grue
end
