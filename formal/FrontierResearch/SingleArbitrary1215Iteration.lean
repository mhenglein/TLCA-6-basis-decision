import FrontierResearch.SingleArbitrary1215Context

/-! The outside of the fixed sequence also has just one hole. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open SinglePayload (hits)
open SingleFollow (fst snd thd)

abbrev AnyOnce := Once (fun _ => True)
variable {f : Row → Row}

theorem addOp (j : AnyOnce f) (b : Row) :
    AnyOnce (fun x => star Body.fork kRow gRow (f x) b) := by
  unfold star pair single
  exact .left (.right trivial (.left (.right trivial
    (.right trivial (.left (.right trivial
      (.left (.right trivial j) trivial)) trivial))) trivial)) trivial

theorem addPick (j : AnyOnce f) :
    AnyOnce (fun x => pick Body.fork kRow gRow (f x) kRow) :=
  .left (.left (.right trivial (.right trivial j)) trivial) trivial

theorem addPad (j : AnyOnce f) (i : Nat) :
    AnyOnce (fun x => pad Body.fork kRow i (f x)) := by
  induction i with
  | zero => exact j
  | succ i ih => exact .right trivial ih

theorem addUses (j : AnyOnce f) (i : Nat) :
    AnyOnce (fun x => repeatUse Body.fork kRow gRow i (f x)) := by
  induction i with
  | zero => exact j
  | succ i ih => exact .left (.left (.right trivial ih) trivial) trivial

def envelope (z : Row) :=
  let q := star Body.fork kRow gRow (part universal) z
  let t := star Body.fork kRow gRow (star Body.fork kRow gRow q seed) kRow
  let p := pick Body.fork kRow gRow t kRow
  let a := inner Body.fork kRow gRow dRow p hole
  shell (middle Body.fork kRow gRow gr a) (instruction Body.fork gr) (field Body.fork gr)

theorem envelopeOnce : AnyOnce envelope := by
  have q : AnyOnce (fun x => star Body.fork kRow gRow (part universal) x) :=
    addArg (f := id) (fun _ _ => trivial) .hole trivial trivial trivial trivial
  have p := addPick (addOp (addOp q seed) kRow)
  exact .left (.left (.left (.left (.right trivial (addUses
    (addPad (.right trivial (.right trivial (.left (.left p trivial) trivial))) 13)
    15)) trivial) trivial) trivial) trivial

def copies (d : Row → Row) (e : Row) : Nat → Row
  | 0 => e
  | i+1 => d (copies d e i)

theorem copiesAreData (i : Nat) : copies block seed i = part (tally i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [copies,ih]; rfl

theorem exactFamily (i : Nat) :
    envelope (copies block seed i) = body (series i) := by
  rw [copiesAreData]
  rfl

theorem oneBlockUndecidable (M : Turing.TM n a)
    (ok : ∀ i, Turing.Correct M [⟨3,envelope (copies block seed i)⟩,K]) : False := by
  apply seriesUndecidable M
  intro i
  specialize ok i
  rw [exactFamily] at ok
  exact ok

end FrontierResearch.SingleArbitrary1215
