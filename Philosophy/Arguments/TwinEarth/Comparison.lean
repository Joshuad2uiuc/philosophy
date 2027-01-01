module

public import Philosophy.Arguments.TwinEarth.Reconstruction

/-!
# Putnam — Twin Earth

Two internally alike ordinary speakers apply the term to the same chemical kind across test
worlds.
-/

@[expose] public section
namespace Philosophy.Arguments.TwinEarth

namespace Comparison
open Reconstruction

-- A separate constructive reading. The letters stand for supported claims.
def routed (f a b : Prop) := (f ∧ a) ∨ (¬ f ∧ b)
def settled (f : Prop) := f ∨ ¬ f

theorem content {a b : Prop} (ab : a ↔ b) (f : Prop) :
    routed f a b ↔ a ∧ settled f := by
  constructor
  · rintro (⟨x,y⟩|⟨x,y⟩)
    · exact ⟨y,.inl x⟩
    exact ⟨ab.mpr y,.inr x⟩
  rintro ⟨h,x|x⟩
  · exact .inl ⟨x,h⟩
  exact .inr ⟨x,ab.mp h⟩

theorem decision {a b : Prop} (ab : a ↔ b) (f g : Prop) :
    (routed f a b ↔ routed g a b) ↔ (a → (settled f ↔ settled g)) := by
  rw [content ab,content ab]
  exact ⟨fun eq ha => ⟨fun x => (eq.mp ⟨ha,x⟩).2, fun x => (eq.mpr ⟨ha,x⟩).2⟩,
    fun eq => ⟨fun ⟨x,y⟩ => ⟨x,(eq x).mp y⟩,fun ⟨x,y⟩ => ⟨x,(eq x).mpr y⟩⟩⟩

theorem one_lab {a b f g : Prop} (same : f ↔ g) :
    routed f a b ↔ routed g a b := by
  exact ⟨fun h => h.elim (fun x => .inl ⟨same.mp x.1,x.2⟩) (fun x => .inr ⟨fun y => x.1 (same.mpr y),x.2⟩),
    fun h => h.elim (fun x => .inl ⟨same.mpr x.1,x.2⟩) (fun x => .inr ⟨fun y => x.1 (same.mp y),x.2⟩)⟩

theorem two_labs {a b f g : Prop} (ab : a ↔ b) (one : settled f) (two : settled g) :
    routed f a b ↔ routed g a b :=
  (decision ab _ _).mpr fun _ => ⟨fun _ => two, fun _ => one⟩

-- Three upward-closed subsets on the chain now ≤ later.
inductive Stage where | never | later | now
  deriving DecidableEq
open Stage

def deny : Stage → Stage
  | never => now
  | _ => never
def both : Stage → Stage → Stage
  | never,_ | _,never => never
  | now,x | x,now => x
  | later,later => later
def either : Stage → Stage → Stage
  | now,_ | _,now => now
  | never,x | x,never => x
  | later,later => later

def report (f a b : Stage) := either (both f a) (both (deny f) b)
theorem postponed :
    report never now now = now ∧ report later now now = later ∧
    report never now now ≠ report later now now ∧
    report never now now = report now now now := by decide

-- Independent proof of either laboratory's judgment in advance.
def covered (f a b : Prop) := (f → a) ∧ (¬ f → b)
theorem consensus {a b : Prop} (ab : a ↔ b) (f : Prop) (test : settled a) :
    covered f a b ↔ a := by
  constructor
  · intro h
    exact test.elim id (fun n => ab.mpr (h.2 (fun hf => n (h.1 hf))))
  exact fun x => ⟨fun _ => x,fun _ => ab.mp x⟩

structure Lab where
  exemplar : Bool
  reportKind : Bool
  deriving DecidableEq

structure Usage where
  familiar : Bool
  specialist : Option Lab
  deriving DecidableEq

abbrev Rule := Usage → Bool
def familiar : Rule := Usage.familiar
def authority (read : Lab → Bool) (s : Usage) : Bool :=
  match s.specialist with
  | none => s.familiar
  | some x => read x
def publicReport := authority Lab.reportKind

-- Two numerically distinct tokens per chemical kind. All look alike.
abbrev Token := Bool × Bool
def appearance (_ : Token) : Unit := ()
def lex (r : Rule) (x y : Usage) : Lexicon Bool Unit Token Bool Unit :=
  ⟨fun _ => (),fun _ i => (r (if i then x else y),i),Prod.fst,fun _ _ => True⟩

theorem coextension (r : Rule) (x y : Usage) :
    (lex r x y).wide true = (lex r x y).wide false ↔ r x = r y :=
  (lex r x y).row_iff true false ⟨(),trivial⟩

theorem receiver (r : Rule) (x y : Usage) (h : r x ≠ r y) :
    let l := lex r x y
    l.primary true = l.primary false ∧ l.wide true ≠ l.wide false ∧
    (∀ {M : Type} (m : Bool → M), Fixes l.inside m → ¬ Fixes m l.wide) ∧
    Fixes l.inside l.matrix := by
  let l := lex r x y
  obtain ⟨u,v,_,_,k⟩ := l.twin_earth (u:=true) (v:=false) rfl h ⟨(),trivial⟩
  exact ⟨u,v,k,l.contextual_reply.1⟩

def A : Lab := ⟨true,true⟩
def B : Lab := ⟨false,false⟩
def mistaken : Lab := ⟨false,true⟩
def trade (localKind : Bool) (l : Lab) : Usage := ⟨localKind,some l⟩
def choose (l k : Lab) (i : Bool) := if i then l else k
def water (r : Rule) := r ⟨true,none⟩ ≠ r ⟨false,none⟩
def sameLook (r : Rule) := r ⟨true,none⟩ = r ⟨false,none⟩
def equal (r : Rule) := r ⟨true,none⟩ = r ⟨true,none⟩
def metals (r : Rule) := r (trade true A) ≠ r (trade true B)
def error (r : Rule) := r (trade true A) = r (trade false mistaken)
def missed (r : Rule) := r (trade true A) ≠ r (trade false mistaken)
def uncertain (r : Rule) :=
  ∀ i, r (trade true A) = r (trade true (choose A mistaken i))
def agreement (r : Rule) :=
  ∀ i j, r (trade true (choose A A i)) = r (trade false (choose A A j))

theorem tokens (r : Rule) (x y : Usage) :
    (lex r x y).anchor true ≠ (lex r x y).anchor false ∧
    appearance ((lex r x y).anchor true) = appearance ((lex r x y).anchor false) := by
  exact ⟨fun h => Bool.noConfusion (congrArg Prod.snd h : true = false),rfl⟩

theorem first :
    water familiar ∧ ¬ sameLook familiar ∧ equal familiar ∧
    ¬ metals familiar ∧ ¬ error familiar ∧ missed familiar ∧
    uncertain familiar ∧ ¬ agreement familiar := by
  simp [water,sameLook,equal,metals,error,missed,uncertain,agreement,familiar,trade]

theorem second :
    water publicReport ∧ ¬ sameLook publicReport ∧ equal publicReport ∧
    metals publicReport ∧ error publicReport ∧ ¬ missed publicReport ∧
    uncertain publicReport ∧ agreement publicReport := by
  simp [water,sameLook,equal,metals,error,missed,uncertain,agreement,
    publicReport,authority,trade,choose,A,B,mistaken,Bool.forall_bool]

def publicKind := authority Lab.exemplar

theorem third :
    water publicKind ∧ ¬ sameLook publicKind ∧ equal publicKind ∧
    metals publicKind ∧ ¬ error publicKind ∧ missed publicKind ∧
    ¬ uncertain publicKind ∧ agreement publicKind := by
  simp [water,sameLook,equal,metals,error,missed,uncertain,agreement,
    publicKind,authority,trade,choose,A,B,mistaken,Bool.forall_bool]

-- Forcing equality without knowing either allegiance asks that all
-- admissible standards on both sides coincide.
theorem all_choices (read : Lab → Bool) (x y : Bool) (a b c d : Lab) :
    (∀ i j, authority read (trade x (choose a b i)) =
            authority read (trade y (choose c d j))) ↔
    read a = read b ∧ read a = read c ∧ read c = read d := by
  simp [Bool.forall_bool,authority,trade,choose]
  grind

theorem diagnosed (ls : Lab → Prop) :
    (∀ k, ls k → ∀ x, publicKind (trade x k) = publicReport (trade x k)) ↔
    ∀ k, ls k → k.exemplar = k.reportKind :=
  ⟨fun h k e => h k e true, fun h k e _ => h k e⟩

-- Agreement on pairwise splits is strictly weaker than right labelling.
theorem swap (r : Lab → Bool) (a b : Lab) (x y : Bool) :
    (authority (fun l => !(r l)) (trade x a) = authority (fun l => !(r l)) (trade y b)) ↔
    authority r (trade x a) = authority r (trade y b) := by
  simp [authority,trade]

theorem bridge :
    let x := trade true A
    let y := trade true mistaken
    (lex publicKind x y).wide true ≠ (lex publicKind x y).wide false ∧
    (lex publicReport x y).wide true = (lex publicReport x y).wide false ∧
    (lex familiar x y).wide true = (lex familiar x y).wide false ∧
    (lex publicKind x y).primary true = (lex publicKind x y).primary false := by
  have t := receiver publicKind (trade true A) (trade true mistaken) (by decide)
  exact ⟨t.2.1,(coextension _ _ _).2 rfl,(coextension _ _ _).2 rfl,t.1⟩

def dissent : Lab := ⟨true,false⟩

theorem divided :
    (∀ i j, publicKind (trade true (choose A dissent i)) =
            publicKind (trade false (choose A dissent j))) ∧
    ¬ (∀ i j, publicReport (trade true (choose A dissent i)) =
            publicReport (trade false (choose A dissent j))) ∧
    ¬ agreement familiar := by
  simp [Bool.forall_bool,publicKind,publicReport,authority,trade,choose,A,dissent,agreement,familiar]

-- A visit need not alter the institution to which one's term belongs.
structure Visit where
  usage : Usage
  affiliation : Option Lab
def governed (v : Visit) := publicKind ⟨v.usage.familiar,v.affiliation⟩
def resident (u : Usage) : Visit := ⟨u,u.specialist⟩
theorem preserve (u : Usage) : governed (resident u) = publicKind u := rfl

theorem travel :
    let away := Visit.mk (trade false B) (some A)
    let old := resident (trade true A)
    let host := resident (trade false B)
    publicKind away.usage = publicKind host.usage ∧
    governed away = governed old ∧ governed away ≠ governed host ∧
    governed (resident ⟨true,none⟩) ≠ governed (resident ⟨false,none⟩) ∧
    ¬ (∀ home, governed ⟨away.usage,some home⟩ = governed old) := by
  refine ⟨rfl,rfl,by decide,by decide,?_⟩
  exact fun h => Bool.noConfusion (h B : false = true)
end Comparison

end Philosophy.Arguments.TwinEarth
end
