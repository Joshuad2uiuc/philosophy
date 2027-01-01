module

public import Init

/-!
# Extensions from defaults and expansions of beliefs

Christian Strasser and G. Aldo Antonelli, SEP *Non-monotonic Logic*,
§§3.4–3.5, compare two fixed points. We use the worlds left open by a
theory to represent its objective content. More beliefs leave fewer worlds.
A state supports exactly the propositions true throughout it. Every subset
is available as a proposition, as for a finite set of Boolean letters.
The empty state represents inconsistency.

Reiter, *A Logic for Default Reasoning* (1980), §2.2, Definition 1, requires
a least closed theory for each guess about the final extension. We give
its dual on world sets. Moore, *Possible-World Semantics for Autoepistemic
Logic* (1984), §§III–IV, tests premises at each valuation while holding
fixed the worlds used to evaluate belief. We use a shallow interpretation.
We do not formalize a correspondence with arbitrary syntactic theories.
-/

@[expose] public section
namespace Philosophy.Logic.Studies.Extensions

abbrev State (W : Type) := W → Prop
variable {W : Type}

def unrestricted : State W := fun _ => True
def deny (p : State W) : State W := fun w => ¬p w
def Supports (s p : State W) : Prop := ∀ w, s w → p w

structure Rule (W : Type) where
  pre : State W
  justification : State W
  result : State W

/-- Use the candidate c for consistency, the current theory s for prerequisites. -/
def Closed (facts : State W) (rules : List (Rule W)) (c s : State W) : Prop :=
  Supports s facts ∧ ∀ d ∈ rules, Supports s d.pre →
    ¬Supports c (deny d.justification) → Supports s d.result

/-- The union of all closed states leaves the most worlds open. -/
def gamma (facts : State W) (rules : List (Rule W)) (c : State W) : State W :=
  fun w => ∃ s, Closed facts rules c s ∧ s w

variable {facts c : State W} {rules : List (Rule W)}

theorem gamma_closed (facts : State W) (rules : List (Rule W)) (c : State W) :
    Closed facts rules c (gamma facts rules c) := by
  constructor
  · rintro w ⟨_, h, hw⟩
    exact h.1 w hw
  · rintro d hd pre ok w ⟨s, h, hw⟩
    exact h.2 d hd (fun v hv => pre v ⟨s, h, hv⟩) ok w hw

def Extension (facts : State W) (rules : List (Rule W)) (c : State W) : Prop :=
  gamma facts rules c = c

theorem extension_iff :
    Extension facts rules c ↔
      Closed facts rules c c ∧ ∀ s, Closed facts rules c s → Supports s c := by
  constructor
  · intro h
    have g := gamma_closed facts rules c
    rw [show gamma facts rules c = c from h] at g
    refine ⟨g, fun s hs w hw => ?_⟩
    have a : gamma facts rules c w := ⟨s, hs, hw⟩
    rwa [show gamma facts rules c = c from h] at a
  · rintro ⟨closed, greatest⟩
    exact funext fun w => propext
      ⟨greatest _ (gamma_closed ..) w, fun h => ⟨c, closed, h⟩⟩

/-! ## Autoepistemic premises and the comparison -/

/-- A sentence is evaluated with a fixed belief state and an actual world.
A theory can be represented by the conjunction of its premises. -/
abbrev Sentence (W : Type) := State W → State W

def objective (p : State W) : Sentence W := fun _ => p
def belief (a : Sentence W) : Sentence W := fun s _ => Supports s (a s)
def neg (a : Sentence W) : Sentence W := fun s w => ¬a s w
def implies (a b : Sentence W) : Sentence W := fun s w => a s w → b s w

/-- Keep exactly the valuations satisfying the premises under this belief state. -/
def Expansion (a : Sentence W) (s : State W) : Prop := a s = s

/-- The fixed point checks both directions of consequence. Every belief
follows from the premises with belief fixed, and every such consequence is believed. -/
theorem expansion_iff (a : Sentence W) (s : State W) :
    Expansion a s ↔ ∀ b : Sentence W, Supports s (b s) ↔ Supports (a s) (b s) := by
  constructor
  · intro h b
    rw [show a s = s from h]
  · intro h
    exact funext fun w => propext
      ⟨(h (objective s)).mp (fun _ => id) w, (h (objective (a s))).mpr (fun _ => id) w⟩

/-- The shape of the translation attributed to Konolige in SEP §3.5.
We test it under Moore's ordinary expansion criterion. -/
def translate (facts : State W) (rules : List (Rule W)) : Sentence W :=
  fun s w => facts w ∧ ∀ d ∈ rules,
    belief (objective d.pre) s w → neg (belief (objective (deny d.justification))) s w →
      d.result w

theorem extension_expands (h : Extension facts rules c) :
    Expansion (translate facts rules) c := by
  obtain ⟨hc, greatest⟩ := extension_iff.mp h
  have incl : Supports c (translate facts rules c) :=
    fun w hw => ⟨hc.1 w hw, fun d hd pre ok => hc.2 d hd pre ok w hw⟩
  have closed : Closed facts rules c (translate facts rules c) :=
    ⟨fun _ hw => hw.1, fun d hd pre ok w hw =>
      hw.2 d hd (fun v hv => pre v (incl v hv)) ok⟩
  exact funext fun w => propext ⟨greatest _ closed w, incl w⟩

/-- When the facts already settle every prerequisite positively the converse holds. -/
theorem agree_on_given_prerequisites (given : ∀ d ∈ rules, Supports facts d.pre) :
    Extension facts rules c ↔ Expansion (translate facts rules) c := by
  refine ⟨extension_expands, fun h => extension_iff.mpr ?_⟩
  have eq : ∀ w, translate facts rules c w ↔ c w := fun w => (congrFun h w).to_iff
  constructor
  · exact ⟨fun w hw => ((eq w).mpr hw).1, fun d hd pre ok w hw =>
      ((eq w).mpr hw).2 d hd pre ok⟩
  · intro s hs w hw
    exact (eq w).mp ⟨hs.1 w hw, fun d hd _ ok =>
      hs.2 d hd (fun v hv => given d hd v (hs.1 v hv)) ok w hw⟩

/-! ## Default examples and the cautious monotony test from SEP §3.4 -/

/-- A default deriving the negation of its own justification has no
extension here. Without its application the justification stays possible. -/
theorem self_defeat (p : State W) (possible : ∃ w, p w) :
    ¬∃ s, Extension unrestricted [⟨unrestricted, p, deny p⟩] s := by
  rintro ⟨s, ext⟩
  obtain ⟨closed, greatest⟩ := extension_iff.mp ext
  have impossible : Supports s (deny p) :=
    Classical.byContradiction fun ok => ok (closed.2 _ (.head _) closed.1 ok)
  have all : Closed unrestricted [⟨unrestricted, p, deny p⟩] s unrestricted := by
    refine ⟨fun _ => id, ?_⟩
    intro d hd _ ok
    obtain rfl := List.mem_singleton.mp hd
    exact False.elim (ok impossible)
  obtain ⟨w, hw⟩ := possible
  exact impossible w (greatest _ all w trivial) hw

namespace Caution

/-- Assume p by default. The second rule presumes its negation only
when the disjunction is already supported. -/
def pair (p q : State W) : List (Rule W) :=
  [⟨unrestricted, p, p⟩, ⟨fun w => p w ∨ q w, deny p, deny p⟩]

theorem pair_closed {p q s : State W} :
    Closed facts (pair p q) c s ↔ Supports s facts ∧
      (¬Supports c (deny p) → Supports s p) ∧
      (Supports s (fun w => p w ∨ q w) → ¬Supports c (deny (deny p)) → Supports s (deny p)) := by
  simp [Closed, pair, Supports, unrestricted]

/-- Without a disjunction among the facts, the second rule cannot get
started by assuming its own result. The only extension supports p. -/
theorem before (p q : State W) (yes : ∃ w, p w) (neither : ∃ w, ¬p w ∧ ¬q w) (s : State W) :
    Extension unrestricted (pair p q) s ↔ s = p := by
  obtain ⟨v, hv⟩ := yes
  obtain ⟨u, hp, hq⟩ := neither
  rw [extension_iff]
  constructor
  · rintro ⟨closed, greatest⟩
    have ok : ¬Supports s (deny p) := by
      intro blocked
      have all : Closed unrestricted (pair p q) s unrestricted :=
        pair_closed.mpr ⟨fun _ => id, fun h => False.elim (h blocked),
          fun pre => False.elim ((pre u trivial).elim hp hq)⟩
      exact blocked v (greatest _ all v trivial) hv
    have entails := (pair_closed.mp closed).2.1 ok
    have base : Closed unrestricted (pair p q) s p :=
      pair_closed.mpr ⟨fun _ _ => trivial, fun _ _ => id,
        fun _ h => False.elim (h (fun x hx hn => hn (entails x hx)))⟩
    exact funext fun w => propext ⟨entails w, greatest _ base w⟩
  · rintro rfl
    exact ⟨pair_closed.mpr ⟨fun _ _ => trivial, fun _ _ => id,
        fun _ h => False.elim (h (fun _ hx hn => hn hx))⟩,
      fun _ h => (pair_closed.mp h).2.1 (fun z => z v hv hv)⟩

/-- Give p ∨ q explicitly. The original extension remains and a rival
extension supports ¬p together with q. In the SEP example attributed to
Makinson the added fact must remain in the rival extension too. Keeping
only the closure of ¬p would wrongly admit a world with neither p nor q. -/
theorem after (p q : State W) (yes : ∃ w, p w) (other : ∃ w, ¬p w ∧ q w) :
    let f := fun w => p w ∨ q w
    let t := fun w => ¬p w ∧ q w
    Extension f (pair p q) p ∧ Extension f (pair p q) t ∧ ¬Supports t p := by
  intro f t
  obtain ⟨v, hv⟩ := yes
  obtain ⟨u, hu⟩ := other
  refine ⟨extension_iff.mpr ?_, extension_iff.mpr ?_, fun h => hu.1 (h u hu)⟩
  · exact ⟨pair_closed.mpr ⟨fun _ hw => Or.inl hw, fun _ _ => id,
        fun _ h => False.elim (h (fun _ hx hn => hn hx))⟩,
      fun _ h => (pair_closed.mp h).2.1 (fun z => z v hv hv)⟩
  · refine ⟨pair_closed.mpr ⟨fun _ hw => Or.inr hw.2,
        fun ok => False.elim (ok (fun _ h => h.1)), fun _ _ _ h => h.1⟩, ?_⟩
    intro s hs w hw
    obtain ⟨hf, _, force⟩ := pair_closed.mp hs
    have np := force hf (fun b => b u hu hu.1) w hw
    exact ⟨np, (hf w hw).resolve_left np⟩

end Caution
/-! ## Moore's examples and a limit of the comparison -/

/-- If I had an older brother, I would believe I had one. Given only
this premise, the sole expansion excludes such a brother. -/
theorem brother (p : State W) (absent : ∃ w, ¬p w) (s : State W) :
    Expansion (implies (neg (belief (objective p))) (objective (deny p))) s ↔ s = deny p := by
  obtain ⟨v, hv⟩ := absent
  have missing : ∀ t : State W, t v → ¬Supports t p := fun _ h b => hv (b v h)
  unfold Expansion
  constructor
  · intro h
    have eq : ∀ w, (¬Supports s p → ¬p w) ↔ s w := fun w => (congrFun h w).to_iff
    have lack := missing _ ((eq v).mp (fun _ => hv))
    exact funext fun w => propext ⟨fun a => (eq w).mpr a lack, fun a => (eq w).mp (fun _ => a)⟩
  · rintro rfl
    exact funext fun w => propext ⟨fun a => a (missing _ hv), fun a _ => a⟩

/-- Moore's paired premises. If p is not believed, conclude q, and conversely. -/
def alternatives (p q : State W) : Sentence W :=
  fun s w => implies (neg (belief (objective p))) (objective q) s w ∧
    implies (neg (belief (objective q))) (objective p) s w

/-- The pair has exactly two expansions whenever neither proposition entails
the other. The unchosen alternative is left open if they can both hold. -/
theorem competing (p q : State W) (left : ∃ w, p w ∧ ¬q w)
    (right : ∃ w, q w ∧ ¬p w) (s : State W) :
    Expansion (alternatives p q) s ↔ s = p ∨ s = q := by
  obtain ⟨v, pv, nq⟩ := left
  obtain ⟨u, qu, np⟩ := right
  constructor
  · intro h
    have eq : ∀ w, ((¬Supports s p → q w) ∧ (¬Supports s q → p w)) ↔ s w :=
      fun w => (congrFun h w).to_iff
    by_cases hp : Supports s p
    · exact Or.inl (funext fun w => propext ⟨hp w, fun a =>
        (eq w).mp ⟨fun b => False.elim (b hp), fun _ => a⟩⟩)
    · have hq : Supports s q := fun w a => ((eq w).mpr a).1 hp
      exact Or.inr (funext fun w => propext ⟨hq w, fun a =>
        (eq w).mp ⟨fun _ => a, fun b => False.elim (b hq)⟩⟩)
  · rintro (rfl | rfl)
    · exact funext fun w => propext ⟨fun a => a.2 (fun b => nq (b v pv)),
        fun a => ⟨fun b => False.elim (b (fun _ => id)), fun _ => a⟩⟩
    · exact funext fun w => propext ⟨fun a => a.1 (fun b => np (b u qu)),
        fun a => ⟨fun _ => a, fun b => False.elim (b (fun _ => id))⟩⟩

/-- If the only rule needs p in order to give p, the unrestricted state
is already closed. Its translation also allows an expansion accepting p.
The two witnesses ensure the expansions are distinct and nonempty. -/
theorem circular (p : State W) (yes : ∃ w, p w) (no : ∃ w, ¬p w) :
    let rules : List (Rule W) := [⟨p, p, p⟩]
    (∀ s, Extension unrestricted rules s ↔ s = unrestricted) ∧
    Expansion (translate unrestricted rules) unrestricted ∧
    Expansion (translate unrestricted rules) p ∧ ¬Extension unrestricted rules p := by
  intro rules
  have fixed : ∀ s, Extension unrestricted rules s ↔ s = unrestricted := by
    have all : ∀ c, Closed unrestricted rules c unrestricted := by
      intro t
      refine ⟨fun _ => id, ?_⟩
      intro d hd pre _
      obtain rfl := List.mem_singleton.mp hd
      exact pre
    intro s
    rw [extension_iff]
    constructor
    · rintro ⟨_, greatest⟩
      exact funext fun w => propext ⟨fun _ => trivial, greatest _ (all s) w⟩
    · rintro rfl
      exact ⟨all _, fun _ _ _ _ => trivial⟩
  obtain ⟨v, hv⟩ := yes
  obtain ⟨u, hu⟩ := no
  refine ⟨fixed, extension_expands ((fixed _).mpr rfl), ?_, ?_⟩
  · apply funext
    intro w
    apply propext
    constructor
    · exact fun a => a.2 _ (.head _) (fun _ => id) (fun b => b v hv hv)
    · refine fun a => ⟨trivial, ?_⟩
      intro d hd _ _
      obtain rfl := List.mem_singleton.mp hd
      exact a
  · intro ext
    exact hu (by rw [(fixed p).mp ext]; trivial)

end Philosophy.Logic.Studies.Extensions
end
