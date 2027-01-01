module

import Philosophy.Logic.Studies.Extensions

namespace ExtensionTests

open Philosophy.Logic.Studies.Extensions

abbrev World := Bool × Bool
def p : State World := fun w => w.1 = true
def q : State World := fun w => w.2 = true

/-- The added disjunction was true throughout the unique original extension.
After the addition the second extension violates the old conclusion. -/
example :
    (∃ s, Extension unrestricted (Caution.pair p q) s) ∧
    (∀ s, Extension unrestricted (Caution.pair p q) s →
      Supports s p ∧ Supports s (fun w => p w ∨ q w)) ∧
    (∃ t, Extension (fun w => p w ∨ q w) (Caution.pair p q) t ∧ ¬Supports t p) := by
  have yes : ∃ w, p w := ⟨(true, false), rfl⟩
  have before := Caution.before p q yes ⟨(false, false), Bool.false_ne_true, Bool.false_ne_true⟩
  have extra := Caution.after p q yes ⟨(false, true), Bool.false_ne_true, rfl⟩
  refine ⟨⟨p, (before p).mpr rfl⟩, ?_, ⟨_, extra.2.1, extra.2.2⟩⟩
  intro s ext
  rw [(before s).mp ext]
  exact ⟨fun _ => id, fun _ hw => Or.inl hw⟩

/-- When the prerequisite is automatic, the translation preserves
even the absence of any extension. -/
example : ¬∃ s, Expansion
    (translate unrestricted [⟨unrestricted, p, deny p⟩]) s := by
  rintro ⟨s, h⟩
  apply self_defeat p ⟨(true, false), rfl⟩
  refine ⟨s, (agree_on_given_prerequisites ?_).mpr h⟩
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  exact fun _ => id

/-- Moore's first expansion leaves q undecided. -/
example : Expansion (alternatives p q) p ∧ ¬Supports p q ∧ ¬Supports p (deny q) :=
  ⟨(competing p q ⟨(true, false), rfl, Bool.false_ne_true⟩
    ⟨(false, true), rfl, Bool.false_ne_true⟩ p).mpr (.inl rfl),
    fun h => Bool.false_ne_true (h (true, false) rfl), fun h => h (true, true) rfl rfl⟩

/-- A candidate containing just the worlds with an older brother
satisfies the premise internally but fails the expansion test. -/
example :
    let a := implies (neg (belief (objective p))) (objective (deny p))
    Supports p (a p) ∧ ¬Expansion a p := by
  refine ⟨fun _ _ lack => False.elim (lack (fun _ => id)), fun h => ?_⟩
  have wrong := (brother p ⟨(false, false), Bool.false_ne_true⟩ p).mp h
  have bad : deny p (true, false) := wrong ▸ (show p (true, false) from rfl)
  exact bad rfl

end ExtensionTests
