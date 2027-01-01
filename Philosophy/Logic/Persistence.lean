module

public import Init

/-!
# Persistent propositional evidence

A world records the evidence available at one stage. Accessibility is reflexive
and transitive. Atomic evidence persists, so by `persists` every formula does.
An implication must hold at every accessible stage, including the current one.

`valid` quantifies over all such models. Its namespace contains sound proof
rules. A finite witness can refute validity via `counter` and `eval_spec`.
The three sites used to check witnesses impose no bound on positive proofs.

The synthetic regression tests number atoms from 0 (a) through 25 (z).
Within each topic `stage_n` and `menu_n` use separate one-based certificate
numbers. The atom legends are local to each topic. See Docs/Persistence.md.
-/

@[expose] public section
namespace Philosophy.Logic.Persistence

/-- Negation is represented by implication to `bot`. -/
inductive Form where
  | atom (k : Nat)
  | bot
  | conj (a b : Form)
  | disj (a b : Form)
  | imp (a b : Form)
open Form

/-- A preorder of stages with persistent evidence for each atom. -/
structure Model where
  W : Type
  sees : W → W → Prop
  refl : ∀ w, sees w w
  trans : ∀ {u v w}, sees u v → sees v w → sees u w
  val : W → Nat → Prop
  grows : ∀ {u v} (k : Nat), sees u v → val u k → val v k

def holds (m : Model) : Form → m.W → Prop
  | atom k, w => m.val w k
  | bot, _ => False
  | conj a b, w => holds m a w ∧ holds m b w
  | disj a b, w => holds m a w ∨ holds m b w
  | imp a b, w => ∀ v, m.sees w v → holds m a v → holds m b v

variable {m : Model} {a b c g : Form} {G : List Form} {u v : m.W}

theorem persists (p : Form) (edge : m.sees u v) :
    holds m p u → holds m p v := by
  induction p with
  | atom k => exact m.grows k edge
  | bot => exact id
  | conj _ _ l r => exact fun h => ⟨l h.1,r h.2⟩
  | disj _ _ l r => exact fun h => Or.imp l r h
  | imp _ _ _ _ => exact fun h z later => h z (m.trans edge later)

def assumes (m : Model) (G : List Form) (w : m.W) := ∀ p, p ∈ G → holds m p w

theorem future (h : assumes m G u) (e : m.sees u v) : assumes m G v :=
  fun p hp => persists p e (h p hp)

theorem add (h : assumes m G u) (ha : holds m a u) : assumes m (a::G) u := by
  intro p hp
  cases hp with
  | head => exact ha
  | tail _ k => exact h _ k

/-- Local semantic consequence at every world in every persistent model. -/
def valid (G : List Form) (p : Form) := ∀ (m : Model) (w : m.W), assumes m G w → holds m p w

/- Each operation below is an implication between semantic consequences.
   Certificates are ordinary Lean terms built from these operations. -/
namespace valid

theorem use (i : a ∈ G) : valid G a := fun _ _ h => h _ i

theorem absurd (i : bot ∈ G) : valid G g := fun _ _ h => False.elim (h _ i)

theorem intro_imp (k : valid (a::G) b) : valid G (imp a b) :=
  fun m _ h v e ha => k m v (add (future h e) ha)

theorem both (l : valid G a) (r : valid G b) : valid G (conj a b) :=
  fun m w h => ⟨l m w h,r m w h⟩

theorem take_left (l : valid G a) : valid G (disj a b) := fun m w h => Or.inl (l m w h)

theorem take_right (r : valid G b) : valid G (disj a b) := fun m w h => Or.inr (r m w h)

theorem unpack (i : conj a b ∈ G) (k : valid (a::b::G) g) : valid G g :=
  fun m w h => k m w (add (add h (h _ i).2) (h _ i).1)

theorem cases_on_or (i : disj a b ∈ G) (l : valid (a::G) g) (r : valid (b::G) g) :
    valid G g := fun m w h => Or.elim (h _ i) (fun x => l m w (add h x)) (fun y => r m w (add h y))

theorem step (i : imp a b ∈ G) (j : a ∈ G) (k : valid (b::G) g) : valid G g :=
  fun m w h => k m w (add h ((h _ i) w (m.refl w) (h _ j)))

theorem curry_rule (i : imp (conj a b) c ∈ G) (k : valid (imp a (imp b c)::G) g) :
    valid G g :=
  fun m w h => k m w (add h (fun _ e ha z f hb =>
    (h _ i) z (m.trans e f) ⟨persists a f ha,hb⟩))

theorem two_rules (i : imp (disj a b) c ∈ G) (k : valid (imp a c::imp b c::G) g) :
    valid G g :=
  fun m w h => k m w (add (add h (fun v e hb => (h _ i) v e (.inr hb)))
    (fun v e ha => (h _ i) v e (.inl ha)))

theorem nested (i : imp (imp a b) c ∈ G) (l : valid (imp b c::G) (imp a b))
    (r : valid (c::G) g) : valid G g := by
  intro m w h
  have bridge : holds m (imp b c) w :=
    fun v e hb => (h _ i) v e (fun _ f _ => persists b f hb)
  exact r m w (add h ((h _ i) w (m.refl w) (l m w (add h bridge))))
end valid

/- A three-world fork. Duplicating both leaves gives the two-state
   calibration. Duplicating every value gives a Boolean valuation. -/
inductive Site where | root | west | east
open Site

def access (x y : Site) : Prop := x = root ∨ x = y

def get : List Nat → Nat → Nat
  | [], _ => 0
  | n :: _, 0 => n
  | _ :: tail, i+1 => get tail i

/-- Rows are indexed by atom. Masks 2 and 4 select west and east, 6 selects
both leaves, and 7 selects all sites. Other and missing entries force nothing. -/
def atom_at (row : List Nat) (w : Site) (a : Nat) : Bool :=
  let bits := get row a
  bits == 7 || match w with
  | root => false
  | west => bits == 2 || bits == 6
  | east => bits == 4 || bits == 6

def sample (row : List Nat) : Model where
  W := Site
  sees := access
  refl := fun _ => Or.inr rfl
  trans := by
    rintro _ _ _ (e|rfl) h
    · exact .inl e
    · exact h
  val := fun w a => atom_at row w a = true
  grows := by
    rintro x y a (rfl|rfl) h
    · change ((get row a == 7) || false) = true at h
      cases y
      · exact h
      · unfold atom_at
        dsimp only
        cases z : (get row a == 7)
        · rw [z] at h
          contradiction
        · rfl
      · unfold atom_at
        dsimp only
        cases z : (get row a == 7)
        · rw [z] at h
          contradiction
        · rfl
    · exact h

def eval (row : List Nat) : Form → Site → Bool
  | atom k,w => atom_at row w k
  | bot,_ => false
  | conj p q,w => eval row p w && eval row q w
  | disj p q,w => eval row p w || eval row q w
  | imp p q,w =>
    let here := fun v => !eval row p v || eval row q v
    match w with
    | root => here root && here west && here east
    | west => here west
    | east => here east

theorem bool_and {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

theorem bool_or {x y : Bool} : (x || y) = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> decide

theorem bool_imp {x y : Bool} : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> decide

theorem eval_spec (row : List Nat) (f : Form) (w : Site) :
    eval row f w = true ↔ holds (sample row) f w := by
  induction f generalizing w with
  | atom => exact Iff.rfl
  | bot => exact ⟨fun bad => Bool.noConfusion bad,fun h => False.elim h⟩
  | conj _ _ l r => exact bool_and.trans (and_congr (l w) (r w))
  | disj _ _ l r => exact bool_or.trans (or_congr (l w) (r w))
  | imp p q l r =>
    have test (v : Site) : (!eval row p v || eval row q v) = true ↔
        (holds (sample row) p v → holds (sample row) q v) :=
      bool_imp.trans (imp_congr (l v) (r v))
    cases w with
    | root =>
      refine (bool_and.trans (and_congr (bool_and.trans
        (and_congr (test root) (test west))) (test east))).trans ?_
      constructor
      · rintro ⟨⟨a,b⟩,c⟩ v _
        change Site at v
        cases v
        · exact a
        · exact b
        · exact c
      · exact fun h => ⟨⟨h root (.inl rfl),h west (.inl rfl)⟩,h east (.inl rfl)⟩
    | west =>
      refine (test west).trans ?_
      constructor
      · rintro ok v (bad|rfl)
        · cases bad
        · exact ok
      · exact fun h => h west (.inr rfl)
    | east =>
      refine (test east).trans ?_
      constructor
      · rintro ok v (bad|rfl)
        · cases bad
        · exact ok
      · exact fun h => h east (.inr rfl)

def all_here (row : List Nat) : List Form → Bool
  | [] => true
  | p::rest => eval row p root && all_here row rest

theorem verified (row : List Nat) (G : List Form) :
    all_here row G = true → assumes (sample row) G root := by
  induction G with
  | nil => rintro _ p h; cases h
  | cons a _ ih =>
    intro h
    have ok := @bool_and (eval row a root) _ |>.mp h
    exact add (ih ok.2) ((eval_spec _ _ _).mp ok.1)

def refutes (row : List Nat) (G : List Form) (g : Form) :=
  all_here row G && !eval row g root

/-- A successful finite refutation gives a counterexample to unrestricted validity. -/
theorem counter (row : List Nat) (h : refutes row G g = true) : ¬valid G g := by
  have pair := (@bool_and (all_here row G) (!eval row g root)).mp h
  intro good
  have facts := verified row G pair.1
  have bad := (eval_spec row g root).mpr (good _ _ facts)
  have no := pair.2
  rw [bad] at no
  contradiction

end Philosophy.Logic.Persistence
