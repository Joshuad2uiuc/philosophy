module

public import Philosophy.Arguments.InformativeIdentity.Readings
public import Philosophy.Arguments.InformativeIdentity.Comparison

/-!
# Frege — Informative identity

Use the listener’s own response classes and representatives to assess whether withholding rules
out belief of the object.
-/

@[expose] public section
namespace Philosophy.Arguments.InformativeIdentity

namespace Revision

open Comparison Reading Attitude

structure Agent where
  recognizes : Bool
  usesTogether : Bool

def aligns (a : Agent) := a.recognizes && a.usesTogether
def peter : Agent := ⟨true,true⟩
def listener : Agent := ⟨true,true⟩
def reporter : Agent := ⟨false,false⟩
def split : Agent := ⟨true,false⟩

def onRecord (a : Agent) : Report := {record with linked := aligns a}
def inherited (r : Reading) (_recipient : Agent) := negative r (onRecord peter)

theorem old (a : Agent) :
    inherited indexed a = true ∧ inherited representative a = true ∧
    fits (onRecord peter) suspend suspend = true := by
  exact ⟨rfl,rfl,rfl⟩

def localNegative (_speaker recipient : Agent) := negative representative (onRecord recipient)

theorem reception :
    localNegative peter listener = true ∧
    localNegative peter reporter = false ∧
    fits (onRecord listener) suspend suspend = true ∧
    fits (onRecord reporter) suspend yes = true ∧
    fits (onRecord reporter) suspend suspend = true := by decide

theorem separation (a : Agent) :
    (∀ b, localNegative b a = aligns a) ∧
    negative indexed (onRecord a) = true ∧
    (fits (onRecord a) suspend yes = true ↔ aligns a = false) := by
  rcases a with ⟨r,t⟩
  cases r <;> cases t <;> exact ⟨fun _ => rfl,rfl,by decide⟩

theorem weaker :
    split.recognizes = listener.recognizes ∧
    localNegative peter split = false ∧
    fits (onRecord split) suspend yes = true ∧
    localNegative reporter listener = true := by decide

variable {G K L : Type}

def safe (p : G → K) (l : G → L) :=
  ∀ w a : G → Prop, excludes p w a → excludes l w a

theorem export_iff (p : G → K) (l : G → L) :
    safe p l ↔ ∀ x y, p x = p y → l x = l y := by
  constructor
  · intro h x y e
    have q : excludes p (fun t => x = t) (fun t => y = t) := by
      rw [Comparison.coverage]
      rintro _ rfl
      exact ⟨_,rfl,e⟩
    obtain ⟨z,ex,ez⟩ := (Comparison.coverage _ _ _).mp (h _ _ q) y rfl
    exact (congrArg l ex).trans ez
  · intro h w a e
    rw [Comparison.coverage] at *
    intro g u
    obtain ⟨z,f,v⟩ := e g u
    exact ⟨z,f,h _ _ v⟩

def key (a : Agent) (u : Bool) := !aligns a && u

theorem readings (p a : Agent) :
    localNegative p a = true ↔
    excludes (key a) (fun t => t = false) (fun _ => True) := by
  rw [Comparison.coverage,(separation a).1 p]
  simp [key]

def own (r : Report) : Agent := ⟨r.linked,r.linked⟩

def retest (r : Report) := negative representative {r with linked := aligns (own r)}

theorem restores :
    [venus,silent,record,aligned,beach,spy,threshold,informed].map retest =
      [false,true,false,true,false,true,true,false] := by
  have h : retest = negative representative := by
    funext r
    simp [retest,aligns,own]
  rw [h]
  exact Comparison.restricted

def portability (p : G → K) (l : G → L) (P Ls : G → Prop) :=
  ∀ w : G → Prop, excludes p w P → excludes l w Ls

theorem classes (p : G → K) (l : G → L) (P Ls : G → Prop) :
    portability p l P Ls ↔
    ∀ g, Ls g → ∃ h, P h ∧ ∀ j, p j = p h → l j = l g := by
  constructor
  · intro u g a
    apply Classical.byContradiction
    intro miss
    have ok : excludes p (fun j => l j ≠ l g) P := by
      rw [Comparison.coverage]
      intro h b
      apply Classical.byContradiction
      intro absent
      apply miss
      refine ⟨h,b,?_⟩
      intro j eq
      exact Classical.byContradiction fun bad => absent ⟨j,bad,eq⟩
    obtain ⟨j,b,e⟩ := (Comparison.coverage _ _ _).mp (u _ ok) g a
    exact b e
  · intro h w u
    rw [Comparison.coverage] at u ⊢
    intro g a
    obtain ⟨x,b,t⟩ := h g a
    obtain ⟨j,d,e⟩ := u x b
    exact ⟨j,d,t j e⟩

theorem fresh :
    excludes id (fun b => b = false) (fun b => b = false) ∧
    ¬portability id id (fun b => b = false) (fun _ => True) ∧
    portability (fun _ : Bool => ()) (fun _ => ()) (fun b => b = false) (fun _ => True) := by
  simp [classes,coverage]

end Revision

end Philosophy.Arguments.InformativeIdentity
end
