module

public import Philosophy.Arguments.Cogito.Memory

@[expose] public section
namespace Philosophy.Arguments.Cogito

namespace JointReports
open Cartesian Reasoning Memory
variable {s : Sorts} {L N : Type}
def joint (p : Names s L) (q : Names s N) : Names s (L × N) :=
  fun t x => (p t x, q t x)
theorem join (p : Names s L) (q : Names s N) (t : s.Time) (e : s.Token) (b : Case s)
    (sole : singleAgent b) :
    report (joint p q) t e b ↔ report p t e b ∧ report q t e b := by
  constructor
  · rintro ⟨x,m,h⟩
    exact ⟨⟨x,m,congrArg Prod.fst h⟩,⟨x,m,congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x,m,h⟩,⟨y,n,k⟩⟩
    obtain ⟨z,_,only⟩ := sole b.point.world t e
    have eq := (only x m.2).trans (only y n.2).symm
    subst y
    exact ⟨x,m,Prod.ext h k⟩

theorem two_labels :
    ¬ separates publicName false true ∧
    ¬ separates (s := People) (fun _ x => x.2) false true ∧
    separates (joint publicName (fun _ x => x.2)) false true := by
  exact ⟨fun h => Bool.noConfusion (congrArg Prod.snd (h (false,true) (false,false) rfl)),
    fun h => Bool.noConfusion (congrArg Prod.fst (h (true,false) (false,false) rfl)),
    fun _ _ h => h⟩
end JointReports
namespace JointReports
open Cartesian Reasoning Memory
def mixed : Case People :=
  let m : Scene People :=
    { mode := fun _ _ _ => .conceive
      agent := fun _ t _ x => if t then x = (false,false) else x.1 ≠ x.2
      bodily := fun _ _ _ => False }
  ⟨m,Thinks m,⟨(),true,(),(false,false)⟩⟩

theorem mismatch :
    own mixed ∧ major mixed ∧ mindAlwaysThinks mixed ∧
    report publicName false () mixed ∧ report (s := People) (fun _ x => x.2) false () mixed ∧
    ¬ existsAt false mixed ∧ ¬ report fullName false () mixed := by
  refine ⟨⟨Or.inl rfl,rfl⟩,fun _ _ _ h => h,fun _ h => h,
    ⟨(false,true),⟨Or.inl rfl,fun h => Bool.noConfusion h⟩,rfl⟩,
    ⟨(true,false),⟨Or.inl rfl,fun h => Bool.noConfusion h⟩,rfl⟩,?_,?_⟩
  · rintro ⟨_,_,h⟩
    exact h rfl
  · rintro ⟨x,m,h⟩
    change x = (false,false) at h
    subst x
    exact m.2 rfl
end JointReports

end Philosophy.Arguments.Cogito
