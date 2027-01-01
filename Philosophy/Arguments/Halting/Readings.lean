module

public import Philosophy.Arguments.Halting.Reconstruction

/-!
# Turing — Undecidability and the halting problem

Independent studies of the same reconstruction. Each namespace specifies its own assumptions.
-/

@[expose] public section
namespace Philosophy.Arguments.Halting

/-!
## Alternative premises

Can an honest partial halting tester confine its abstentions to finitely many self-queries?
-/

namespace Alternatives
open Reconstruction Reconstruction.Cmd
def pad (n : Nat) (p : Cmd) := seq p (copy n n)

theorem transparent (n : Nat) (p : Cmd) (s t : State) :
    Exec (pad n p) s t ↔ Exec p s t := by
  have ident (u : State) : put u n (u n) = u := by
    funext j
    by_cases eq : j = n <;> simp [put, eq]
  constructor
  · intro h
    obtain ⟨u,e,c⟩ := seq_iff.mp h
    rw [(copy_iff.mp c).trans (ident u)]
    exact e
  exact fun e => seq_iff.mpr ⟨t,e,copy_iff.mpr (ident t).symm⟩

theorem large (n : Nat) (p : Cmd) : n ≤ code (pad n p) := by
  have lower (x y : Nat) : y ≤ pack x y := Nat.le_add_left _ _
  exact Nat.le_trans (lower n n) (Nat.le_trans (lower 4 _)
    (Nat.le_trans (lower (code p) _) (lower 5 _)))

theorem unbounded_gaps {c : Cmd} (sound : Honest Halts c) (bound : Nat) :
    ∃ p, bound < code p ∧ ¬ Stops c (query (code p) (code p)) ∧
      ¬ Halts p (code p) ∧ (∀ s t, Exec p s t ↔ Exec (diagonal c) s t) := by
  let n := bound + 1
  have sim (p : Cmd) (x : Nat) : Halts (pad n p) x ↔ Halts p x :=
    exists_congr (fun _ => transparent n p _ _)
  have gap := forced_gap (pad n) sim sound
  exact ⟨pad n (diagonal c), large n _, gap.1, fun h => gap.2 ((sim _ _).mp h), transparent n _⟩

theorem successes_and_silence (bound : Nat) :
    (∀ x, Stops cautious (query (code skip) x)) ∧
    ∃ p, bound < code p ∧ ¬ Stops cautious (query (code p) (code p)) := by
  obtain ⟨p,h,g,_⟩ := unbounded_gaps partial_witness.1 bound
  exact ⟨partial_witness.2,p,h,g⟩
end Alternatives

/-!
## Boundary case

Can an honest halting tester miss two programs that disagree about halting on the same control
input?
-/

namespace Boundary
open Reconstruction Reconstruction.Cmd
inductive Mode where
  | zero
  | one
  | wait
open Mode

def ender : Mode → Cmd
  | zero => skip
  | one => inc 0
  | wait => loop 2 skip

def flag (x : Nat) := put (input x) 2 1
def body (c : Cmd) := seq (dec 2) (seq (diagonal c) (copy 0 2))
def test (c : Cmd) (m : Mode) :=
  seq (inc 2) (seq (loop 0 (body c)) (ender m))

theorem bits (c : Cmd) :
    Exec (test c zero) (input 0) (flag 0) ∧
    Exec (test c one) (input 0) (put (flag 0) 0 1) ∧
    flag 0 0 = 0 ∧ put (flag 0) 0 1 0 = 1 := by
  exact ⟨⟨3,rfl⟩,⟨3,rfl⟩,rfl,rfl⟩

theorem refuses (c : Cmd) : ¬ Halts (test c wait) 0 := by
  rintro ⟨t,h⟩
  obtain ⟨v,first,rest⟩ := seq_iff.mp h
  have ev : v = flag 0 := deterministic first ⟨1,rfl⟩
  subst v
  obtain ⟨u,looped,⟨f,fin⟩⟩ := seq_iff.mp rest
  have eu : u = flag 0 := deterministic looped ⟨1,rfl⟩
  subst u
  change run f (loop 2 skip) (flag 0) = some t at fin
  clear first looped
  induction f with
  | zero => cases fin
  | succ f ih =>
    rw [run, ite_eq_right (by simp [flag,put] : flag 0 2 ≠ 0)] at fin
    obtain ⟨u,l,r⟩ := bind_iff.mp fin
    have e : u = flag 0 := deterministic (a := skip) ⟨f,l⟩ ⟨1,rfl⟩
    subst u
    exact ih r

theorem positive (c : Cmd) (m : Mode) (x : Nat) (nz : x ≠ 0) :
    Halts (test c m) x ↔ Halts (diagonal c) x := by
  have clearFlag : Exec (dec 2) (flag x) (input x) := by
    refine ⟨1,?_⟩
    rw [run]
    congr 1
    funext j
    by_cases e : j = 2 <;> simp [e,flag,put,input]
  have ne : flag x 0 ≠ 0 := nz
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨v,first,rest⟩ := seq_iff.mp h
    have ev : v = flag x := deterministic first ⟨1,rfl⟩
    subst v
    obtain ⟨_,⟨f,looped⟩,_⟩ := seq_iff.mp rest
    cases f with
    | zero => cases looped
    | succ f =>
      rw [run,ite_eq_right ne,bind_iff] at looped
      obtain ⟨u,step,_⟩ := looped
      obtain ⟨w,cleared,ran⟩ := seq_iff.mp (show Exec (body c) _ u from ⟨f,step⟩)
      rw [deterministic cleared clearFlag] at ran
      obtain ⟨t,ec,_⟩ := seq_iff.mp ran
      exact ⟨t,ec⟩
  · intro h
    obtain ⟨t,ct,z⟩ := (diagonal_iff c x).mp h
    have diag : Exec (diagonal c) (input x) t :=
      seq_iff.mpr ⟨query x x,copy_iff.mpr rfl,seq_iff.mpr ⟨_,ct,1,by simp [spin,run,z]⟩⟩
    let u := put t 2 (t 0)
    have step : Exec (body c) (flag x) u :=
      seq_iff.mpr ⟨_,clearFlag,seq_iff.mpr ⟨_,diag,copy_iff.mpr rfl⟩⟩
    have z0 : u 0 = 0 := z
    have z2 : u 2 = 0 := z
    obtain ⟨f,hf⟩ := step
    have looped : Exec (loop 0 (body c)) (flag x) u := by
      refine ⟨f+2,?_⟩
      rw [run,ite_eq_right ne,extra_fuel hf]
      change run (f+1) _ _ = _
      rw [run,ite_eq_left z0]
    have fin : Stops (ender m) u := by
      cases m with
      | zero => exact ⟨u,1,rfl⟩
      | one => exact ⟨_,1,rfl⟩
      | wait => exact ⟨u,1,by simp [ender,run,z2]⟩
    obtain ⟨r,er⟩ := fin
    exact ⟨r,seq_iff.mpr ⟨flag x,⟨1,rfl⟩,seq_iff.mpr ⟨_,looped,er⟩⟩⟩
theorem distinction (c : Cmd) :
    (∀ x, Halts (test c zero) x ↔ Halts (test c one) x) ∧
    Halts (test c zero) 0 ∧ ¬ Halts (test c wait) 0 ∧
    (∀ x, x ≠ 0 → (Halts (test c zero) x ↔ Halts (test c wait) x)) := by
  refine ⟨?_,⟨_,(bits c).1⟩,refuses c,fun x h =>
    (positive c zero x h).trans (positive c wait x h).symm⟩
  intro x
  by_cases h : x = 0
  · subst x
    exact ⟨fun _ => ⟨_,(bits c).2.1⟩, fun _ => ⟨_,(bits c).1⟩⟩
  exact (positive c zero x h).trans (positive c one x h).symm

def Miss (c p : Cmd) := ¬ Stops c (query (code p) (code p))

theorem local_gap {c p : Cmd} {goal : Cmd → Nat → Prop}
    (correct : ∀ t, Exec c (query (code p) (code p)) t →
      (t 0 ≠ 0 ↔ goal p (code p)))
    (sim : goal p (code p) ↔ Halts (diagonal c) (code p)) :
    Miss c p ∧ ¬goal p (code p) := by
  have gap : Miss c p := by
    rintro ⟨t,ran⟩
    have eq := (correct t ran).trans (sim.trans (diagonal_iff c (code p)))
    by_cases z : t 0 = 0
    · exact eq.mpr ⟨_,ran,z⟩ z
    obtain ⟨u,eu,zu⟩ := eq.mp z
    exact z (deterministic ran eu ▸ zu)
  exact ⟨gap,fun h => by
    obtain ⟨u,eu,_⟩ := (diagonal_iff _ _).mp (sim.mp h)
    exact gap ⟨_,eu⟩⟩

theorem halt_gap {c : Cmd} (sound : Honest Halts c) (m : Mode) :
    Miss c (test c m) ∧ ¬ Halts (test c m) (code (test c m)) := by
  have nz : code (test c m) ≠ 0 := fun h => by
    have he : test c m = skip := numbering h
    cases he
  exact local_gap (sound _ _) (positive c m _ nz)

theorem printing {c : Cmd} (sound : Honest Emits c) :
    (∀ m, Miss c (announceStop (test c m))) ∧
    Emits (announceStop (test c zero)) 0 ∧ ¬Emits (announceStop (test c wait)) 0 := by
  refine ⟨?_,(print_reduction _ _).mpr (distinction c).2.1,
    fun h => refuses c ((print_reduction _ _).mp h)⟩
  intro m
  have nz : code (announceStop (test c m)) ≠ 0 := fun h => by
    have he : announceStop (test c m) = skip := numbering h
    cases he
  exact (local_gap (sound _ _)
    ((print_reduction _ _).trans (positive c m _ nz))).1

theorem realized :
    (∀ x, Stops cautious (query (code skip) x)) ∧
    (∀ m, Miss cautious (test cautious m)) :=
  ⟨partial_witness.2, fun m => (halt_gap partial_witness.1 m).1⟩
end Boundary

/-!
## Related arguments

Why would a machine copying a diagonal digit wait forever when another machine could print that
very digit?
-/

namespace Exchange

open Reconstruction

variable {M : Type}

inductive Recipe (M : Type)
| direct (bit : Nat → Option Bool)
| copy (list : Nat → M)
| invert (list : Nat → M)

-- A digit requires finite evidence for its source. A prefix checks all digits.
inductive Writes (r : M → Recipe M) : M → Nat → Bool → Prop
| direct {p n b f} : r p = .direct f → f n = some b → Writes r p n b
| copy {p n b L} : r p = .copy L → Writes r (L n) n b → Writes r p n b
| invert {p n b L} : r p = .invert L → Writes r (L n) n b → Writes r p n (!b)

def Productive (r : M → Recipe M) (p : M) := ∀ n, ∃ b, Writes r p n b
def SoundList (r : M → Recipe M) (L : Nat → M) := ∀ n, Productive r (L n)
def Ready (r : M → Recipe M) (L : Nat → M) :=
  ∀ n, ∃ b, Writes r (L n) n b
def CompleteList (r : M → Recipe M) (L : Nat → M) :=
  ∀ p, Productive r p → ∃ n, L n = p

variable {r : M → Recipe M} {p : M} {L : Nat → M}

theorem productive (plan : r p = .copy L) (ok : Ready r L) :
    Productive r p := by
  intro n
  obtain ⟨b,h⟩ := ok n
  exact ⟨b,.copy plan h⟩

theorem dependency {n b} (h : Writes r p n b) :
    ∀ q k, r q = .copy L → L k = q → p = q → n = k → False := by
  induction h with
  | direct plan _ | invert plan _ _ =>
    intro q k e _ same _
    subst same
    rw [e] at plan
    contradiction
  | copy plan _ ih =>
    intro q k e hit same hk
    subst same k
    rw [e] at plan
    cases plan
    exact ih _ _ e hit hit rfl

def Prefix (r : M → Recipe M) (p : M) (i : Nat) :=
  ∀ j, j < i → ∃ b, Writes r p j b

theorem stalled (plan : r p = .copy L) (k : Nat) (hit : L k = p)
    (prior : ∀ j, j < k → Productive r (L j)) :
    Prefix r p k ∧ ¬Prefix r p (k+1) := by
  constructor
  · intro j h
    obtain ⟨b,e⟩ := prior j h j
    exact ⟨b,.copy plan e⟩
  · intro h
    obtain ⟨b,e⟩ := h k (by omega)
    exact dependency e p k plan hit rfl rfl

theorem omitted (plan : r p = .copy L) (ok : Ready r L) :
    Productive r p ∧ (∀ n, L n ≠ p) ∧ ¬CompleteList r L := by
  have a := productive plan ok
  have skip : ∀ n, L n ≠ p := by
    intro n hit
    obtain ⟨b,e⟩ := a n
    exact dependency e p n plan hit rfl rfl
  exact ⟨a,skip,fun all => (all p a).elim (fun n e => skip n e)⟩

theorem unique {n b} (h : Writes r p n b) :
    ∀ c, Writes r p n c → b = c := by
  induction h with
  | direct plan e =>
    intro c k
    cases k with
    | direct q a =>
      rw [plan] at q
      cases q
      exact Option.some.inj (e.symm.trans a)
    | _ => grind
  | copy plan _ ih =>
    intro c k
    cases k with
    | copy q a =>
      rw [plan] at q
      cases q
      exact ih _ a
    | _ => grind
  | invert plan _ ih =>
    intro c k
    cases k with
    | invert q a =>
      rw [plan] at q
      cases q
      exact congrArg Bool.not (ih _ a)
    | _ => grind

def Same (r : M → Recipe M) (p q : M) :=
  ∀ n b, Writes r p n b ↔ Writes r q n b
def Sequences (r : M → Recipe M) (L : Nat → M) :=
  ∀ p, Productive r p → ∃ n, Same r p (L n)

theorem complement (plan : r p = .invert L) (ok : Ready r L) :
    Productive r p ∧ ¬Sequences r L := by
  have a : Productive r p := by
    intro n
    obtain ⟨b,e⟩ := ok n
    exact ⟨_,.invert plan e⟩
  refine ⟨a,?_⟩
  intro all
  obtain ⟨n,h⟩ := all p a
  obtain ⟨b,e⟩ := ok n
  have diff := unique e _ ((h n _).mp (.invert plan e))
  cases b <;> contradiction

def listing (n : Nat) := n+1
def model : Nat → Recipe Nat
| 0 => .copy listing
| _+1 => .direct (fun _ => some false)

theorem redundant : SoundList model listing ∧ Sequences model listing ∧
    Productive model 0 ∧ ¬CompleteList model listing := by
  have lit (i n : Nat) : Writes model (listing i) n false :=
    .direct (f := fun _ => some false) rfl rfl
  have good : SoundList model listing := fun i n => ⟨_,lit i n⟩
  have diag := omitted (r := model) (p := 0) rfl (fun n => good n n)
  refine ⟨good,?_,diag.1,diag.2.2⟩
  intro p _
  refine ⟨0,fun n b => ?_⟩
  have own : Writes model p n false := by
    cases p with
    | zero => exact .copy (L := listing) rfl (lit n n)
    | succ i => exact lit i n
  exact ⟨fun h => unique own b h ▸ lit 0 n,fun h => unique (lit 0 n) _ h ▸ own⟩

def Enough (r : M → Recipe M) (L : Nat → M) := ∀ n, Prefix r (L n) (n+1)

theorem finite_print (ok : Enough r L) :
    (r p = .copy L → ¬CompleteList r L) ∧
    (r p = .invert L → ¬Sequences r L) := by
  have k : Ready r L := fun j => ok j j (Nat.lt_succ_self j)
  exact ⟨fun h => (omitted h k).2.2,fun h => (complement h k).2⟩

def short : Nat → Recipe Nat
| 0 => .copy listing
| k+1 => .direct (fun i => if i ≤ k then some false else none)

theorem short_rows : Enough short listing ∧
    (∀ n, ¬Productive short (listing n)) ∧
    Productive short 0 ∧ ¬CompleteList short listing := by
  have ready : Enough short listing := by
    intro n j lt
    exact ⟨false,.direct (f := fun i => if i ≤ n then some false else none)
      rfl (ite_eq_left (by omega))⟩
  have gap := omitted (p := 0) rfl (show Ready short listing from fun n => ready n n (by omega))
  refine ⟨ready,?_,gap.1,gap.2.2⟩
  intro n h
  obtain ⟨b,x⟩ := h (n+1)
  cases x with
  | direct plan v => simp [listing,short] at plan; subst_vars; simp at v; omega
  | _ => simp [listing,short] at *

def rawBit (_ _ : Nat) := false
def equations (i n : Nat) : Recipe Nat :=
  if n = i then .copy id else .direct (fun _ => some false)

theorem equations_only (k : Nat) :
    (∀ p : Nat, ∃ n, id n = p) ∧
    (∀ n, rawBit k n = rawBit (id n) n) ∧
    Prefix (equations k) k k ∧ ¬Prefix (equations k) k (k+1) := by
  refine ⟨fun p => ⟨p,rfl⟩,fun _ => rfl,?_⟩
  apply stalled (L := id) (by simp [equations]) k rfl
  intro j lt n
  have ne : j ≠ k := by omega
  exact ⟨false,.direct (f := fun _ => some false) (by simp [ne,equations]) rfl⟩

-- An external output specification. Every demanded digit requires the
-- same finite terminating run. No computable code for a total test is used.
noncomputable def boot (u : Cmd × Nat) : Recipe (Cmd × Nat) := by
  classical
  exact .direct (fun _ => if Halts u.1 u.2 then some true else none)

theorem reduction (c : Cmd) (x : Nat) :
    Productive boot (c,x) ↔ Halts c x := by
  classical
  constructor
  · intro h
    obtain ⟨b,w⟩ := h 0
    cases w with
    | direct a e =>
      simp [boot] at a
      subst_vars
      simp at e
      exact e.1
    | _ => simp [boot] at *
  · intro h n
    exact ⟨true,.direct (f := fun _ => some true) (by simp [boot,h]) rfl⟩

theorem inherited_gap {c : Cmd}
    (h : Honest (fun p x => Productive boot (p,x)) c) :
    ¬Total c := by
  intro all
  exact no_decider ⟨c,fun p x t e => (h p x t e).trans (reduction p x),all⟩

theorem rejection (test : M → Bool)
    (ok : ∀ q, test q = true → Productive r q)
    (selected : ∀ n, test (L n) = true)
    (coverage : ∀ q, test q = true → ∃ n, L n = q)
    (plan : r p = .copy L) : Productive r p ∧ test p = false := by
  have good : Ready r L := fun n => ok _ (selected n) n
  obtain ⟨a,b,_⟩ := omitted plan good
  refine ⟨a,?_⟩
  cases eq : test p with
  | false => rfl
  | true =>
    obtain ⟨n,e⟩ := coverage p eq
    exact (b n e).elim

end Exchange

end Philosophy.Arguments.Halting
end
