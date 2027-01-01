module

public import Philosophy.Arguments.ChineseRoom.Readings
public import Philosophy.Arguments.ChineseRoom.Comparison

/-!
# Searle — The Chinese Room

Preserve every transition up to a single invertible internal coding with external interfaces
fixed.
-/

@[expose] public section
namespace Philosophy.Arguments.ChineseRoom

namespace Revision

open Comparison View

abbrev Wire := Bool → Bool
def aligns (d e : Device) (b c f : Wire) :=
  d.input = e.input ∧ (∀ i, f (d.unit i) = e.unit i) ∧
  (∀ i, e.out (f i) = d.out i) ∧ ∀ i, c (f i) = b i

def preserves (d e : Device) (b c : Wire) :=
  ∃ f : Wire, (∀ i, f (f i) = i) ∧ aligns d e b c f

def requires (r : View) (e : Device) (_ : Wire) :=
  ∀ u, valid r (made e True False) u → u

theorem previous :
    (∀ b, ¬requires functional altered b ∧ ¬requires causal altered b) ∧
    (∀ u, valid functional (made altered True False) u ∧
      valid causal (made altered True False) u) := by
  have any (r : View) (u : Prop) (nm : r ≠ material) :
      valid r (made altered True False) u :=
    ⟨fun _ => trivial,fun e => False.elim (nm e),
     fun _ _ h => False.elim (compensation.2 h),fun _ b => False.elim b⟩
  exact ⟨fun _ => ⟨fun h => h False (any _ _ (by decide)), fun h => h False (any _ _ (by decide))⟩,
    fun u => ⟨any _ _ (by decide),any _ _ (by decide)⟩⟩

def revised (copy : Copy) (c : Wire) (u : Prop) :=
  valid causal copy u ∧ (copy.known → preserves original copy.chip id c → u)

theorem transfer (c : Wire) :
    (∀ u, revised (made altered True False) c u → u) ↔ c = Bool.not := by
  constructor
  · intro h
    obtain ⟨f,_,_,a,_,b⟩ := h (preserves original altered id c)
      ⟨(previous.2 _).2,fun _ e => e⟩
    funext i
    have e := b (!i)
    have z : f (!i) = i := by simpa [original,altered] using a (!i)
    exact (congrArg c z).symm.trans e
  · rintro rfl u h
    exact h.2 trivial ⟨Bool.not,by simp,rfl,fun _ => rfl,by simp [original,altered,made],by simp⟩

theorem realized (c : Wire) : revised (made altered True False) c True :=
  ⟨(previous.2 _).2,fun _ _ => trivial⟩

theorem script (c : Wire) (u : Prop) :
    revised inside c u ∧ ¬refute functional false false true :=
  ⟨⟨carrier _ _,fun e => False.elim e⟩,(denials _).2.1⟩

theorem observable (e : Device) (c : Wire) (h : e.input = id) :
    preserves original e id c ↔
      matchesPublic original e ∧ (∀ i, c (e.unit i) = i) := by
  constructor
  · rintro ⟨f,_,_,k,o,t⟩
    have m : f = e.unit := funext k
    subst f
    exact ⟨fun i => by simpa [publicReply,h,original] using (o i).symm, t⟩
  · rintro ⟨p,t⟩
    refine ⟨e.unit,?_,h.symm,fun _ => rfl,?_,t⟩
    · have n : e.unit false ≠ e.unit true := fun b =>
        Bool.false_ne_true ((t _).symm.trans ((congrArg c b).trans (t _)))
      intro i
      cases e0 : e.unit false <;> cases e1 : e.unit true <;> cases i <;> simp_all
    · intro i
      simpa [publicReply,h,original] using (p i).symm

def quiet : Wire := fun _ => false
def rich : Device := ⟨id,id,quiet⟩
def collapsed : Device := ⟨id,quiet,quiet⟩

theorem hidden :
    matchesPublic rich collapsed ∧
    (∀ i, quiet (rich.unit i) = quiet (collapsed.unit i)) ∧
    ¬preserves rich collapsed quiet quiet := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  rintro ⟨f,inv,_,e,_⟩
  have h : f false = f true := (e false).trans (e true).symm
  exact Bool.false_ne_true ((inv _).symm.trans ((congrArg f h).trans (inv _)))

theorem retest (d : Device) :
    aligns original d id id id ↔ complete original d := by
  simp [aligns,complete,funext_iff,eq_comm]

theorem cases_checked :
    (∀ u, revised (made altered True False) Bool.not u → u) ∧
    revised (made altered True False) id False := by
  refine ⟨(transfer _).mpr rfl,(previous.2 _).2,?_⟩
  intro _ h
  have e := (transfer id).mp (fun _ g => g.2 trivial h)
  exact Bool.false_ne_true (congrFun e false)

end Revision

end Philosophy.Arguments.ChineseRoom
end
