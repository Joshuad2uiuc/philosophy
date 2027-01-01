module

public import Philosophy.Arguments.DivineExistence.Anselm
public import Philosophy.Arguments.DivineExistence.Fifth
public import Philosophy.Arguments.DivineExistence.Leibniz
public import Philosophy.Arguments.Ontological.ScottKB

/-!
# Gaunilo's two challenges

[Gaunilo, In Behalf of the Fool §§4–6, and Anselm's Reply III, V, VIII](https://sourcebooks.web.fordham.edu/basis/anselm-gaunilo.asp),
trans. Sidney Norton Deane (1903, reprinted 1926). Does understanding the
words furnish the object of comparison? Does surpassing other lands in
riches qualify a lost island for the argument?

Only Anselm is a historical interlocutor. The other six tests are
retrospective. They use the earlier reconstructions' own notions of a
joint instance and their own restrictions on which features transfer.
No equation of picturability with metaphysical possibility is assumed.
-/

@[expose] public section
namespace Philosophy.Critiques.Ontological.Gaunilo

open Philosophy.Arguments.DivineExistence
open Philosophy.Arguments.Ontological

/-! ## Understanding the description

Anselm appeals in Reply VIII to comparison with lesser goods. Even the
ability to picture each successive improvement leaves a question about
the availability of a maximal content. -/

open Anselm in
theorem hearing_anselm {C I S : Type} (m : Reading C I S)
    (heard : m.understands) (picture : Envision m) (rank : RealityRank m) :
    (Grasp m ↔ ∃ c, Maximal m c ∧ Realized m c) ∧
    ascending.understands ∧ Envision ascending ∧ RealityRank ascending ∧
    (∀ c, CanPicture ascending c ∧ ascending.greater (c + 1) c) ∧
    ¬ ∃ c, Maximal ascending c := by
  obtain ⟨h, _, p, r, _, _, noTop⟩ := countermodel_without_grasp
  refine ⟨⟨?_, ?_⟩, h, p, r, ?_, noTop⟩
  · intro grasp
    obtain ⟨c, top⟩ := grasp heard
    exact ⟨c, top, realized_of_maximal m picture rank top⟩
  · rintro ⟨c, top, _⟩ _
    exact ⟨c, top⟩
  · exact fun c => ⟨⟨true, trivial, c, rfl, Or.inl rfl⟩, Nat.lt_succ_self c⟩

/- Even granting the clarity premise and separate instances of all
the features leaves the possible joint instance to be justified. -/
open Fifth in
theorem hearing_descartes {W I F : Type} (m : Model W I F)
    (meaning : semantics m) (all : supreme m) (perfect : existencePerfect m)
    (clear : m.clear) (stable : essential m) :
    (realization m ↔ actualInstance m) ∧
    semantics divided ∧ supreme divided ∧ existencePerfect divided ∧
    divided.clear ∧ essential divided ∧
    (∀ f, divided.perfection f → ∃ x w, divided.existsAt x w ∧ divided.holds f x w) ∧
    ¬ realization divided ∧ ¬ actualInstance divided ∧ ¬ necessaryInstance divided := by
  refine ⟨⟨?_, ?_⟩, countermodel_without_realization⟩
  · exact fun possible => (actual_and_necessary_instances m meaning all perfect clear possible stable).1
  · exact fun actual _ => ⟨m.actual, actual⟩

/- Exhaustive conflict analysis supplies a joint instance independently
of what a hearer can picture. Testing every pair cannot replace analysis. -/
open Leibniz in
theorem hearing_leibniz {W D Q : Type} (m : Frame W D Q) (h : assumptions m) :
    (compatible m (perfection m) ∧ actual m) ∧
    pairwise triple ∧ noOpposedPositives triple ∧ perfection triple triple.existence ∧
    existenceBridge triple ∧ stability triple ∧
    ¬ compatible triple (perfection triple) ∧ ¬ analysis triple ∧ ¬ actual triple := by
  obtain ⟨test, pos, ep, bridge, stable⟩ := h
  have joint := joint_possibility m test pos _ (fun _ hq => hq)
  exact ⟨⟨joint, actual_of_compatible m ep bridge stable joint⟩, pairwise_without_joint_possibility⟩

/- Three individuals, with a property positive when two possess it.
Every pair of positive properties shares a bearer. The full collection
has none. The omitted premise says that bearing all of them is positive. -/
open ScottKB ScottKB.Tests in
theorem hearing_scott {W I : Type} {r : Access W} {pos : Positive W I}
    (sc : Scott r pos) (sym : B r) :
    (valid (dia r (ex (G pos))) ∧ valid (box r (ex (G pos)))) ∧
    (∀ p q, majority p () → majority q () → ∃ x, p x () ∧ q x ()) ∧
    A1a majority ∧ A1b majority ∧ A2 Eq majority ∧ ¬ A3 majority ∧
    A4 Eq majority ∧ A5 Eq majority ∧ B (@Eq Unit) ∧
    ¬ Target Eq majority ∧ ¬ dia Eq (ex (G majority)) () := by
  obtain ⟨a, b, c, d, e, f, g, miss⟩ := omit_a3
  refine ⟨⟨godlike_possible sc.a1a sc.a2 sc.a3, necessary_existence sc sym⟩,
    ?_, a, b, c, d, e, f, g, miss, ?_⟩
  · intro p q hp hq
    suffices (p .a () ∧ q .a ()) ∨ (p .b () ∧ q .b ()) ∨ (p .c () ∧ q .c ()) by
      rcases this with h | h | h
      · exact ⟨.a, h⟩
      · exact ⟨.b, h⟩
      · exact ⟨.c, h⟩
    unfold majority at hp hq
    grind
  · rintro ⟨_, rfl, x, hx⟩
    exact majority_no_g x hx

/-! ## What would the island need?

Reply V distinguishes exceeding other beings from allowing no greater
conceivable rival. In our reading, the same distinction applies to
restricting the comparison to a kind. -/

namespace Lands
open Anselm

variable {C I S : Type} (m : Reading C I S) (kind : C → Prop)

def Best (c : C) := kind c ∧ m.conceivable c ∧
  ∀ d, kind d → m.conceivable d → ¬ m.greater d c

/- A rival must remain in the comparison class for the reductio to work. -/
def Stays (c : C) := ¬ Realized m c →
  ∃ d, kind d ∧ m.conceivable d ∧ m.counterpart d c ∧ CanPicture m d

theorem local_parity {c : C} (best : Best m kind c) (rank : RealityRank m)
    (stay : Stays m kind c) : Realized m c := by
  apply Classical.byContradiction
  intro absent
  obtain ⟨d, k, vis, same, pictured⟩ := stay absent
  exact best.2.2 d k vis (rank c d best.2.1 absent vis same pictured)

/-- The local condition alone is too cheap as a defence of the analogy.
If the best land exists, absence has no cases to check. -/
theorem stays_iff_realized {c : C} (best : Best m kind c) (rank : RealityRank m) :
    Stays m kind c ↔ Realized m c :=
  ⟨local_parity m kind best rank, fun existsHere missing => (missing existsHere).elim⟩

/-- Every counterpart of a member of the kind belongs to that kind.
This condition makes no reference to realization or rank. -/
def Preserves := ∀ c d, kind c → m.counterpart d c → kind d

theorem stays_of_preserves (picture : Envision m) (preserve : Preserves m kind)
    {c : C} (member : kind c) (visible : m.conceivable c) : Stays m kind c := by
  intro absent
  obtain ⟨d, vis, same, pictured⟩ := picture c visible absent
  exact ⟨d, preserve c d member same, vis, same, pictured⟩

theorem parity_of_preserves (picture : Envision m) (rank : RealityRank m)
    (preserve : Preserves m kind) {c : C} (best : Best m kind c) : Realized m c :=
  local_parity m kind best rank (stays_of_preserves m kind picture preserve best.1 best.2.1)

-- 0 is ordinary land, 1 is the missing island, 2 a higher good outside
-- the kind. The example deliberately lets a counterpart change kind.
def coast : Reading Nat Nat Unit where
  understands := True
  conceivable := fun c => c ≤ 2
  greater := fun d c => c < d
  actual := fun i c => i = c ∧ c ≠ 1
  imagines := fun _ => True
  depicts := fun _ i c => i = c
  counterpart := fun d c => d = c + 1

def land (c : Nat) := c ≤ 1

end Lands

open Anselm Lands in
theorem island_anselm :
    Envision coast ∧ RealityRank coast ∧ Grasp coast ∧
    Realized coast 0 ∧ Best coast land 1 ∧ CanPicture coast 1 ∧
    ¬ Stays coast land 1 ∧ ¬ Realized coast 1 ∧
    Maximal coast 2 ∧ Realized coast 2 ∧ ¬ Maximal coast 1 := by
  have picture : Envision coast := by
    intro c _ missing
    have e : c = 1 := Classical.byContradiction fun ne => missing ⟨c, rfl, ne⟩
    subst c
    exact ⟨2, Nat.le_refl 2, rfl, (), trivial, 2, rfl⟩
  have rank : RealityRank coast := by
    intro c d _ _ _ same _
    change d = c + 1 at same
    exact same.symm ▸ Nat.lt_succ_self c
  have best : Best coast land 1 :=
    ⟨Nat.le_refl 1, Nat.le_succ _, fun _ localLand _ => Nat.not_lt_of_ge localLand⟩
  have top : Maximal coast 2 := ⟨Nat.le_refl 2, fun _ vis => Nat.not_lt_of_ge vis⟩
  have missing : ¬ Realized coast 1 := fun ⟨_, _, ne⟩ => ne rfl
  exact ⟨picture, rank, fun _ => ⟨2, top⟩, ⟨0, rfl, by decide⟩, best, ⟨(), trivial, 1, rfl⟩,
    fun stay => missing (local_parity coast land best rank stay), missing, top,
    realized_of_maximal coast picture rank top,
    fun peak => peak.2 2 top.1 (Nat.lt_succ_self 1)⟩

namespace Lands
open Anselm

-- Leave land 0 absent, land 1 realized and good 2 outside the kind.
-- With preservation the two lands are each other's counterparts.
-- Without it both lands point exclusively to 2. Only the pairing changes.
def comparison (inside : Bool) : Reading Nat Nat Unit :=
  { coast with
    actual := fun i c => i = c ∧ c ≠ 0
    counterpart := fun d c => if inside then d + c = 1 else d = 2 ∧ c < 2 }

theorem comparison_rules (inside : Bool) :
    Envision (comparison inside) ∧ RealityRank (comparison inside) ∧
    Best (comparison inside) land 1 ∧ ¬ Realized (comparison inside) 0 := by
  have missing_zero (c : Nat) (h : ¬ Realized (comparison inside) c) : c = 0 :=
    Classical.byContradiction fun ne => h ⟨c, rfl, ne⟩
  refine ⟨?_, ?_, ⟨Nat.le_refl 1, Nat.le_succ _, fun _ k _ => Nat.not_lt_of_ge k⟩,
    fun ⟨_, _, ne⟩ => ne rfl⟩
  · intro c _ h
    obtain rfl := missing_zero c h
    cases inside
    · exact ⟨2, Nat.le_refl 2, ⟨rfl, by decide⟩, (), trivial, 2, rfl⟩
    · exact ⟨1, Nat.le_succ _, rfl, (), trivial, 1, rfl⟩
  · intro c d _ h _ same _
    obtain rfl := missing_zero c h
    change 0 < d
    change (if inside then d + 0 = 1 else d = 2 ∧ 0 < 2) at same
    split at same <;> omega

end Lands

/- The first model shows why the rule matters to the proof. The two
controls then hold realization fixed. Both have a best land and a missing
lower land. Only the global rule ensures an in-kind rival for the latter
in these controls. The upper land also has a counterpart in both. -/
open Anselm Lands in
theorem island_boundary (inside : Bool) :
    let m := comparison inside
    (Best coast land 1 ∧ ¬ Realized coast 1 ∧ ¬ Preserves coast land) ∧
    Envision m ∧ RealityRank m ∧ Best m land 1 ∧
    (Stays m land 1 ↔ Realized m 1) ∧ Realized m 1 ∧
    (∃ d, m.counterpart d 1) ∧ (Preserves m land ↔ inside = true) ∧
    (land 0 ∧ m.greater 1 0 ∧ ¬ Realized m 0 ∧ (Stays m land 0 ↔ inside = true)) := by
  intro m
  obtain ⟨picture, rank, _, _, best, _, _, missing, _⟩ := island_anselm
  have noRule : ¬ Preserves coast land :=
    fun rule => missing (parity_of_preserves coast land picture rank rule best)
  obtain ⟨visible, order, top, absent⟩ := comparison_rules inside
  have preserves : Preserves m land ↔ inside = true := by
    constructor
    · intro rule
      cases inside
      · have outside : 2 ≤ 1 := rule 0 2 (Nat.zero_le _) ⟨rfl, by decide⟩
        omega
      · rfl
    · rintro rfl c d _ same
      change d + c = 1 at same
      change d ≤ 1
      omega
  refine ⟨⟨best, missing, noRule⟩, visible, order, top,
    stays_iff_realized m land top order, ?_, ?_, preserves, Nat.zero_le _,
    Nat.lt_succ_self _, absent, ?_⟩
  · cases inside
    · exact ⟨1, rfl, by decide⟩
    · exact parity_of_preserves _ _ visible order (preserves.mpr rfl) top
  · cases inside
    · exact ⟨2, rfl, by decide⟩
    · exact ⟨0, rfl⟩
  · constructor
    · intro h
      obtain ⟨d, k, _, same, _⟩ := h absent
      change d ≤ 1 at k
      cases inside
      · have outside : d = 2 := same.1
        omega
      · rfl
    · exact fun h => stays_of_preserves m land visible (preserves.mpr h)
        (Nat.zero_le _) (Nat.zero_le _)

/- Retain the original contingent feature and candidates. Adding
necessary existence as another required feature cannot give a
contingent bearer the power to satisfy the stronger description. -/
def strengthened : Fifth.Model Bool Bool Bool :=
  { Fifth.contingent with perfection := fun _ => True, included := fun _ => True }

open Fifth in
theorem island_descartes :
    (semantics contingent ∧ supreme contingent ∧ contingent.clear ∧
      realization contingent ∧ essential contingent ∧ ¬ existencePerfect contingent ∧
      ¬ actualInstance contingent ∧ ¬ necessaryInstance contingent) ∧
    semantics strengthened ∧ supreme strengthened ∧ strengthened.clear ∧
    existencePerfect strengthened ∧ essential strengthened ∧
    ¬ realization strengthened ∧ ¬ actualInstance strengthened := by
  refine ⟨countermodel_without_existence_perfection, ?_⟩
  unfold semantics supreme existencePerfect realization essential actualInstance exemplifies
  simp [strengthened, contingent, scene, Bool.forall_bool]

/-! A quality limited to an island. The bearer retains every perfection,
while the shoreline can disappear. Both people exist in both situations. -/
namespace Shore
open Leibniz

inductive Feature where
  | being | richness | coastline

open Feature

def world (keep : Bool) : Frame Bool Bool Feature where
  here := false
  present := fun _ _ => True
  has := fun q w x => match q with
    | being => True
    | richness => x = true
    | coastline => x = true ∧ (w = true ∨ keep = true)
  positive := fun _ => True
  unlimited := fun q => q ≠ coastline
  decomposes := fun _ => False
  opposed := fun _ _ => False
  existence := being

theorem admitted (keep : Bool) : assumptions (world keep) := by
  refine ⟨?_, fun _ _ _ _ => id, ⟨trivial, (by intro e; cases e), id⟩, fun _ _ _ _ => trivial, ?_⟩
  · intro S miss
    apply False.elim
    apply miss
    refine ⟨true, true, trivial, ?_⟩
    intro q _
    cases q with
    | being => trivial
    | richness => rfl
    | coastline => exact ⟨rfl, Or.inl rfl⟩
  · intro q _ _ perfect _ _ h
    cases q with
    | being | richness => exact h
    | coastline => exact (perfect.2.1 rfl).elim

end Shore

open Leibniz Shore in
theorem island_leibniz (keep : Bool) :
    let m := world keep
    assumptions m ∧ actual m ∧ compatible m (fun _ => True) ∧
    ¬ perfection m .coastline ∧
    ((∃ x, bears m (fun _ => True) m.here x) ↔ keep = true) := by
  intro m
  have h : assumptions m := admitted keep
  obtain ⟨a, p, e, b, s⟩ := h
  refine ⟨admitted keep, actual_of_analysis m a p e b s, ⟨true, true, trivial, ?_⟩,
    fun bad => bad.2.1 rfl, ?_⟩
  · intro q _
    cases q with
    | being => trivial
    | richness => rfl
    | coastline => exact ⟨rfl, Or.inl rfl⟩
  · constructor
    · rintro ⟨x, _, all⟩
      exact (show x = true ∧ (false = true ∨ keep = true) from
        all .coastline trivial).2.resolve_left Bool.false_ne_true
    · intro on
      refine ⟨true, trivial, ?_⟩
      intro q _
      cases q with
      | being => trivial
      | richness => rfl
      | coastline => exact ⟨rfl, Or.inr on⟩

/- With Scott's full property domain, calling the conjunction of G and
a further property positive is equivalent to declaring that property
positive. A disjoint island cannot inherit the status of G. -/
open ScottKB in
theorem island_scott {W I : Type} {r : Access W} {pos : Positive W I}
    (sc : Scott r pos) (sym : B r) (island : Property W I) (w : W) :
    (pos (fun x v => G pos x v ∧ island x v) w ↔ pos island w) ∧
    (pos island w ↔ ∃ x, G pos x w ∧ island x w) ∧
    (pos island w → box r (ex island) w) := by
  obtain ⟨x, rep⟩ := represented sc sym w
  have gx : G pos x w := fun p h => (rep p).mp h
  refine ⟨?_, ?_, ?_⟩
  · rw [rep, rep island]
    exact ⟨And.right, fun hx => ⟨gx, hx⟩⟩
  · constructor
    · exact fun h => ⟨x, gx, gx island h⟩
    · rintro ⟨y, gy, land⟩
      exact Classical.byContradiction fun no => flawlessness sc.a1b gy island no land
  · intro h v edge
    exact ⟨x, (diagonal sc.a1a sc.a2 sc.a5 sym w v).mp edge ▸ gx island h⟩

/- Keep a single interpretation of positivity. On the same world an
island with an instance distinct from the selected individual fails the
test. Including the selected individual passes it. -/
open ScottKB in
theorem island_test :
    let pos := pointed (fun _ : Unit => false)
    let land : Bool → Property Unit Bool := fun owner x _ => x = owner
    Scott Eq pos ∧ B (@Eq Unit) ∧
      (∀ owner, ex (land owner) () ∧
        (pos (fun x v => G pos x v ∧ land owner x v) () ↔ owner = false)) := by
  intro pos land
  obtain ⟨sc, sym⟩ := pointed_model (fun _ : Unit => false)
  refine ⟨sc, sym, fun owner => ⟨⟨owner, rfl⟩, ?_⟩⟩
  exact (island_scott sc sym (land owner) ()).1.trans eq_comm

end Philosophy.Critiques.Ontological.Gaunilo
end
