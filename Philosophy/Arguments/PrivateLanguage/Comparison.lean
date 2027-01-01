module

public import Philosophy.Arguments.PrivateLanguage.Reconstruction

/-!
# Wittgenstein — Private language

Do the act of naming and the surrounding practice settle whether a positive diary mark on this
occasion is right?
-/

@[expose] public section
namespace Philosophy.Arguments.PrivateLanguage

namespace Comparison

abbrev Episode := Bool × Bool
def A : Episode := (false,false)
def B : Episode := (false,true)
def C : Episode := (true,false)
def D : Episode := (true,true)
abbrev Rule := Episode → Prop
def fst : Rule := fun x => x.1 = A.1
def snd : Rule := fun x => x.2 = A.2
def full : Rule := fun x => x = A
def anyRule (_ : Rule) := True
def single (f : Rule) := f = fst ∨ f = snd
def color (f : Rule) := f = fst
def both (f : Rule) := single f ∨ f = full
def fits (scope : Rule → Prop) (examples : List Episode) (f : Rule) :=
  scope f ∧ f A ∧ ∀ x ∈ examples, ¬f x
def says (scope : Rule → Prop) (examples : List Episode) (x : Episode) (answer : Prop) :=
  (∃ f, fits scope examples f) ∧ ∀ f, fits scope examples f → (f x ↔ answer)

theorem equivalence (f : Rule) (h : f A) :
    Equivalence (Reconstruction.splitBy f) ∧ ∀ x, Reconstruction.splitBy f A x ↔ f x :=
  ⟨Reconstruction.partition_law _, fun _ => ⟨fun p => p.mp h, fun t => ⟨fun _ => t, fun _ => h⟩⟩⟩

theorem original :
    ¬Reconstruction.FixedBy A (· = C) B ∧ ¬Reconstruction.FixedBy A (· = B) C := by
  simp [Reconstruction.fixation_iff, A,B,C]

theorem initial (n : Nat) :
    (∀ f : Rule, (∀ _ : Fin n, f A) ∧ f A ↔ f A) ∧
    (∃ f, fits anyRule [] f) ∧
    ¬says anyRule [] B True ∧ ¬says anyRule [] B False ∧
    says anyRule [B] B False ∧ says color [] B True := by
  have l : fits anyRule [] fst := by simp [fits,anyRule,fst]
  have r : fits anyRule [] snd := by simp [fits,anyRule,snd]
  refine ⟨fun _ => ⟨And.right, fun h => ⟨fun _ => h,h⟩⟩,⟨_,l⟩,?_,?_,?_,?_⟩
  · exact fun h => Bool.noConfusion ((h.2 snd r).mpr trivial)
  · exact fun h => (h.2 fst l).mp rfl
  · refine ⟨⟨snd,by simp [fits,anyRule,snd,A,B]⟩, fun f h => ?_⟩
    simp [h.2.2 B (by simp)]
  · exact ⟨⟨fst,by simp [fits,color,fst]⟩, fun f h => by rw [show f = fst from h.1]; simp [fst,A,B]⟩

theorem diagonal {p : Rule → Prop} (left : p fst) (right : p snd) :
    (∃ f, fits p [D] f ∧ f B) ∧ ¬says p [D] B True := by
  exact ⟨⟨fst,by simp [fits,left,fst,A,D],rfl⟩,fun h =>
    Bool.noConfusion ((h.2 snd (by simp [fits,right,snd,A,D])).mpr trivial)⟩

theorem learn :
    says single [C] B True ∧ says single [B] C True := by
  constructor
  · refine ⟨⟨fst,by simp [fits,single,fst,A,C]⟩, ?_⟩
    rintro f ⟨(rfl|rfl),_,h⟩ <;> simp [fst,snd,A,B,C] at h ⊢
  · refine ⟨⟨snd,by simp [fits,single,snd,A,B]⟩, ?_⟩
    rintro f ⟨(rfl|rfl),_,h⟩ <;> simp [fst,snd,A,B,C] at h ⊢

theorem wider {p : Rule → Prop} (extra : p full) :
    ¬says p [C] B True ∧ ¬says p [B] C True := by
  constructor
  · intro h
    have k := (h.2 full (by simp [fits,full,extra,A,C])).mpr trivial
    simp [full,A,B] at k
  · intro h
    have k := (h.2 full (by simp [fits,full,extra,A,B])).mpr trivial
    simp [full,A,C] at k

theorem cases_test :
    ¬says anyRule [D] B True ∧ ¬says single [D] B True ∧ ¬says both [D] B True ∧
    (¬says anyRule [C] B True ∧ ¬says anyRule [B] C True) ∧
    (¬says both [C] B True ∧ ¬says both [B] C True) :=
  ⟨(diagonal (p:=anyRule) trivial trivial).2,
    (diagonal (p:=single) (.inl rfl) (.inr rfl)).2,
    (diagonal (p:=both) (.inl (.inl rfl)) (.inl (.inr rfl))).2, wider trivial, wider (.inr rfl)⟩

variable {E I : Type}
def matchesAll (test : I → E → Prop) (used : I → Prop) (x : E) :=
  ∀ i, used i → test i x
def consistent (test : I → E → Prop) (yes no : E → Prop) (used : I → Prop) :=
  (∃ i, used i) ∧ (∀ x, yes x → matchesAll test used x) ∧
    (∀ x, no x → ¬matchesAll test used x)
def remaining (test : I → E → Prop) (yes : E → Prop) (i : I) :=
  ∀ x, yes x → test i x

theorem strongest (test : I → E → Prop) (yes no : E → Prop)
    (sat : ∃ used, consistent test yes no used) :
    consistent test yes no (remaining test yes) := by
  obtain ⟨used, ⟨i,hi⟩, p,q⟩ := sat
  have h : ∀ j, used j → remaining test yes j := fun j hj x hx => p x hx j hj
  exact ⟨⟨i,h i hi⟩,fun x hx _ e => e x hx,fun x hx k => q x hx (fun j hj => k j (h j hj))⟩

theorem generalizes (test : I → E → Prop) (yes no : E → Prop)
    (sat : ∃ used, consistent test yes no used) (x : E) :
    (∀ used, consistent test yes no used → matchesAll test used x) ↔
      matchesAll test (remaining test yes) x :=
  ⟨fun h => h _ (strongest test yes no sat),
    fun h _ c i hi => h i (fun y p => c.2.1 y p i hi)⟩

def check (i : Bool) (x : Nat × Nat) := if i then x.1 = 0 else x.2 = 0
def taught (cert : Prop) (x : Nat × Nat) := x = (0,0) ∨ (cert ∧ x = (0,2))
def rejected (x : Nat × Nat) := x = (1,0)

theorem new_value (cert : Prop) :
    (∃ used, consistent check (taught cert) rejected used) ∧
    ((∀ used, consistent check (taught cert) rejected used →
      matchesAll check used (0,1)) ↔ cert) ∧
    ¬Reconstruction.FixedBy (0,0) (taught cert) (0,1) := by
  have sat : ∃ used, consistent check (taught cert) rejected used := by
    refine ⟨(· = true),⟨true,rfl⟩,?_,?_⟩
    · rintro x (rfl|⟨_,rfl⟩) i rfl <;> rfl
    · rintro x rfl h
      exact Nat.noConfusion (show 1 = 0 from h true rfl)
  refine ⟨sat,?_,by simp [Reconstruction.fixation_iff,taught]⟩
  rw [generalizes _ _ _ sat]
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have bad := h false (by simp [remaining,taught,n,check])
    simp [check] at bad
  · intro c i h
    cases i
    · have bad := h (0,2) (.inr ⟨c,rfl⟩)
      simp [check] at bad
    · rfl

end Comparison

end Philosophy.Arguments.PrivateLanguage
end
