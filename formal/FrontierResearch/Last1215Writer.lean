import FrontierResearch.Last1215Print

/-! A writer for the actual binary tape of the two-rule input.
Besides the five copies of the test, there are two synchronized
padding lengths. All seven sites use the same index. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open SingleArbitrary1215 (series tally universal selfInput atConstant indexOf largeConstant)
open Turing (TM Runs Correct)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

open Bracket Bracket.E
open SingleArbitrary1215 (AnyOnce copies FromIndex unitOp)
open Binary (rules tape inputBits write_bits)
open Diagonal (Eqv)
variable {p : Bool → CL}

def part (m : CL) := encode Body.fork kRow gRow m
def next (a : Row) := node Body.fork kRow gRow (part Turing.next) a
def before (a : Row) := pad Body.fork kRow 12 a
def after (a : Row) := trail Body.fork kRow 12 a

theorem nestRight {f} (u : AnyOnce f) (b : Row) (j : Nat) :
    AnyOnce (fun a => pad Body.fork b j (f a)) := by
  induction j with
  | zero => exact u
  | succ _ ih => exact .right trivial ih

theorem nestLeft {f} (u : AnyOnce f) (b : Row) (j : Nat) :
    AnyOnce (fun a => trail Body.fork b j (f a)) := by
  induction j with
  | zero => exact u
  | succ _ ih => exact .left ih trivial

theorem pairRight {f} (u : AnyOnce f) (a : Row) :
    AnyOnce (fun y => pair Body.fork kRow gRow a (f y)) :=
  .right trivial (.right trivial (.right trivial (nestRight u kRow 3)))

theorem nextOnce : AnyOnce next :=
  pairRight (pairRight (f := id) .hole (part Turing.next)) _

theorem copiesNext (i : Nat) : copies next (part .k) i = part (tally i) := by
  induction i with
  | zero => rfl
  | succ _ ih => rw [copies,ih]; rfl

def onTrees (f g : Nat → Row) (i : Nat) := Body.fork (f i) (g i)
def base (x : Row) (_ : Nat) := x
theorem treeMap (p : Bool → CL) : Morph onTrees unitOp (fun f _ => tree p f) :=
  ⟨fun a b => forkTree a b⟩

theorem printStart (p : Bool → CL) : tree p (fun i => start (series i)) := by
  have t := iterTree (p:=p) nextOnce (constTree (part .k))
  have e : (fun i => copies next (part .k) i) = (fun i => part (tally i)) :=
    funext copiesNext
  change tree p (fun i => copies next (part .k) i) at t
  rw [e] at t
  have r := treeMap p
  have v : tree p (base kRow) := constTree _
  have w : tree p (base gRow) := constTree _
  have z : tree p (base (part universal)) := constTree _
  have a : tree p (base (initial Body.fork kRow gRow)) := constTree _
  exact r.invoke (K:=()) (G:=()) (T:=()) (S:=()) v w
    (r.node (K:=()) (G:=()) (A:=()) (B:=()) v w z t) a

theorem reps {D : Row → Row} (f : Nat → Row → Row)
    (s : ∀ l a, D (f l a) = f (l+12) a) (j i : Nat) (a : Row) :
    copies D (f j a) i = f (j+12*i) a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [copies,ih,s,Nat.mul_succ,← Nat.add_assoc]

theorem beforeEq (a : Row) (i : Nat) :
    copies before (pad Body.fork kRow 1528 a) i = pad Body.fork kRow (width i) a := by
  rw [reps (pad Body.fork kRow) (fun _ _ => rfl)]
  rw [show 1528+12*i=width i by unfold width half;omega]

theorem afterEq (a : Row) (i : Nat) :
    copies after (trail Body.fork kRow 1560 a) i = trail Body.fork kRow (width i+32) a := by
  rw [reps (trail Body.fork kRow) (fun _ _ => rfl)]
  rw [show 1560+12*i=width i+32 by unfold width half;omega]

theorem printCore (p : Bool → CL) : tree p (fun i => protect jump (start (series i)) (width i)) := by
  have t : tree p (fun i => pad Body.fork kRow (width i) (sequence 5)) := by
    rw [show (fun i => pad Body.fork kRow (width i) (sequence 5)) =
      (fun i => copies before (pad Body.fork kRow 1528 (sequence 5)) i) from
      funext fun i => (beforeEq _ i).symm]
    exact iterTree (D:=before) (nestRight (f:=id) .hole kRow 12) (constTree _)
  have r := treeMap p
  have a := r.pad (K:=()) (A:=()) (printStart p) 5 t
  exact forkTree (constTree jump) a

theorem printRow (p : Bool → CL) : tree p rowAt := by
  have t := liftTree (p:=p) (nestLeft (f:=id) .hole kRow 1560) (printCore p)
  have r := iterTree (D:=after) (nestLeft (f:=id) .hole kRow 12) t
  have e : (fun i => copies after
      (trail Body.fork kRow 1560 (protect jump (start (series i)) (width i))) i) =
      (fun i => gated jump (start (series i)) (width i)) :=
    funext fun i => afterEq _ i
  change tree p (fun i => copies after
    (trail Body.fork kRow 1560 (protect jump (start (series i)) (width i))) i) at r
  rw [e] at r
  exact forkTree (forkTree (constTree (.fork gr (.fork kr hole))) r) (constTree kRow)

theorem writer (p : Bool → CL) : word p (fun i => rules (family i)) := by
  have t : word p (fun i => Binary.body Binary.variableWord (rowAt i)) := printRow p
  have f (a : Binary.Word) : word p (fun _ => a) := fixed _
  exact join (cat (f (Binary.unary 3)) t) (f (rules [K]))

theorem familyTape (M : TM n a) : FromIndex M (fun i => inputBits (family i)) := by
  let p := Turing.digitCode M
  obtain ⟨d,h⟩ := Prints.ap (writer p) (fixed .k)
  exact ⟨d,fun i => (h i).trans (write_bits p (rules (family i)) .k)⟩

end FrontierResearch.Last1215
