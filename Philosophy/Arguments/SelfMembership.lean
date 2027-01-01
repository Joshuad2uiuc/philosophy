module

public import Philosophy.Arguments.SelfMembership.Readings
public import Philosophy.Arguments.SelfMembership.Comparison

/-!
# Russell — Self-membership

Transfer the contradiction at an eligible representative only when service of that person would
give self-service. A unique provider per client does not supply this inference.
-/

@[expose] public section
namespace Philosophy.Arguments.SelfMembership

namespace Revision
variable {U : Type}
abbrev Work (U : Type) := U → U → Prop
-- The customer is the first argument. The provider is the second.
def service (staff : U → Prop) (r : Work U) (c : U) :=
  ∃ b, staff b ∧ r c b
def exactRange (staff : U → Prop) (r : Work U) :=
  ∀ c, service staff r c ↔ ¬ r c c
def sole (staff : U → Prop) (r : Work U) :=
  ∀ c x y, staff x → staff y → r c x → r c y → x = y
def representative (staff : U → Prop) (r : Work U) :=
  ∃ b, ∀ c, service staff r c ↔ r c b
def two (staff : U → Prop) := ∃ a b, staff a ∧ staff b ∧ a ≠ b

variable {staff : U → Prop} {r : Work U}

theorem original (h : exactRange staff r) (whole : representative staff r) : False := by
  obtain ⟨b,k⟩ := whole
  have rev := (k b).symm.trans (h b)
  exact Comparison.direct r b rev.mp rev.mpr

theorem point (h : exactRange staff r) (b : U) (active : staff b)
    (back : service staff r b → r b b) : False :=
  Comparison.direct r b (fun s => (h b).mp ⟨b,active,s⟩)
    (fun t => back ((h b).mpr t))

theorem another (h : exactRange staff r) (b : U) (active : staff b) :
    ¬ r b b ∧ ∃ a, staff a ∧ r b a ∧ b ≠ a := by
  have no : ¬ r b b := fun y => point h b active (fun _ => y)
  obtain ⟨a,v,g⟩ := (h b).mpr no
  exact ⟨no,a,v,g,fun e => no (e.symm ▸ g)⟩

theorem pair_required (h : exactRange staff r) (live : ∃ a, staff a) : two staff := by
  obtain ⟨a,v⟩ := live
  obtain ⟨b,k,_,ne⟩ := (another h a v).2
  exact ⟨a,b,v,k,ne⟩

theorem singleton (a : U) (h : exactRange (fun b => b = a) r) : False := by
  apply original h
  refine ⟨a,fun c => ⟨?_,fun y => ⟨a,rfl,y⟩⟩⟩
  rintro ⟨_,rfl,y⟩
  exact y

def rota (a b : U) : Work U := fun c p => c = a ∧ p = b ∨ c ≠ a ∧ p = a

theorem construct (a b : U) (ha : staff a) (hb : staff b) (ne : a ≠ b) :
    exactRange staff (rota a b) ∧ sole staff (rota a b) ∧
    (∀ c, ¬ rota a b c c) ∧ (∀ c p, rota a b c p → staff p) := by
  have no : ∀ c, ¬ rota a b c c := by
    rintro c (⟨rfl,d⟩|⟨n,d⟩)
    · exact ne d
    · exact n d
  refine ⟨fun c => ⟨fun _ => no c,?_⟩,?_,no,?_⟩
  · intro _
    by_cases e : c = a
    · exact ⟨b,hb,.inl ⟨e,rfl⟩⟩
    · exact ⟨a,ha,.inr ⟨e,rfl⟩⟩
  · rintro c x y _ _ (⟨e,rfl⟩|⟨e,rfl⟩) (⟨f,rfl⟩|⟨f,rfl⟩)
    · rfl
    · exact False.elim (f e)
    · exact False.elim (e f)
    · rfl
  · rintro c _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact hb
    · exact ha

theorem exact_limit (live : ∃ a, staff a) :
    (∃ f, exactRange staff f ∧ sole staff f) ↔ two staff := by
  constructor
  · rintro ⟨_,h,_⟩
    exact pair_required h live
  · rintro ⟨a,b,ha,hb,ne⟩
    have z := construct a b ha hb ne
    exact ⟨_,z.1,z.2.1⟩

theorem two_only (a b : U) (h : exactRange (fun x => x = a ∨ x = b) r) :
    r a b ∧ r b a := by
  obtain ⟨x,hx,w,k⟩ := (another h a (.inl rfl)).2
  obtain ⟨y,hy,v,l⟩ := (another h b (.inr rfl)).2
  cases hx with
  | inl e => exact False.elim (k e.symm)
  | inr e =>
    cases hy with
    | inl f => exact ⟨e ▸ w,f ▸ v⟩
    | inr f => exact False.elim (l f.symm)
end Revision
namespace Revision
inductive Chair where | a | b | c
def next : Chair → Chair
 | .a => .b
 | .b => .c
 | .c => .a
def circle (x y : Chair) := next x = y
theorem cycle :
    exactRange (fun _ => True) circle ∧ sole (fun _ => True) circle ∧
    (∀ x, ∃ y, circle y x) ∧ (∀ x y, circle x y → ¬ circle y x) := by
  have no : ∀ x y, circle x y → ¬ circle y x := by
    rintro x y e
    change next x = y at e
    subst y
    cases x <;> intro h <;> cases h
  refine ⟨fun x => ⟨fun _ h => no x x h h,fun _ => ⟨next x,True.intro,rfl⟩⟩,
    fun _ _ _ _ _ a b => Eq.trans (Eq.symm a) b,?_,no⟩
  intro x
  cases x
  · exact ⟨.c,rfl⟩
  · exact ⟨.a,rfl⟩
  · exact ⟨.b,rfl⟩
end Revision

end Philosophy.Arguments.SelfMembership
end
