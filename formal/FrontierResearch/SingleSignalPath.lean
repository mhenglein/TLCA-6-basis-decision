import FrontierResearch.SingleSignalSize

/-! The maximum path score bounds all state indices, counting the guard as a step. -/
namespace FrontierResearch.SingleSignalPath
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleBeaconBase

open SingleShape (Block dot)
open SingleSignalCode
open SingleSignalEval
open SingleSignalTest (test)
variable {a b c d : Tag} {r : Block} {i j k n m : Nat} {f g : Code}
open SingleSignalSize
open SingleInnerPath (delta)
open SingleInnerDecision (right)

open SingleLeaf (size)

theorem cost (f : Code) (r : Block) : index (compute f r) ≤ delta r := by
  induction r with
  | leaf => exact Nat.zero_le _
  | fork x y l w =>
    rw [compute,delta]
    exact Nat.le_trans (join _ _ _) (by omega)

theorem need (a : test r f) : 7 ≤ delta r := by
  simp only [test,Bool.and_eq_true] at a
  have b : accepts r f := a.2
  have g := cost f r
  unfold accepts at b
  split at b
  · rename_i i e
    obtain rfl := of_decide_eq_true b
    rw [e] at g
    exact g
  contradiction

theorem upper (r : Block) : delta r < size r := by
  induction r with
  | leaf => exact Nat.zero_lt_one
  | fork x y l w =>
    rw [size,delta];omega

theorem small (f : Code) (r : Block) : index (compute f r) < size r :=
  Nat.lt_of_le_of_lt (cost f r) (upper r)

theorem unit (h : size r = 1) : r = dot := by
  cases r with
  | leaf i => cases i with
    | none => rfl
    | some i => cases i
  | fork x y =>
    rw [size] at h
    have := pos x
    have := pos y
    exfalso;omega

theorem maximal (h : delta r + 1 = size r) : r = right (delta r) := by
  induction r with
  | leaf i => exact unit rfl
  | fork x y _ ih =>
    rw [size,delta] at h
    have := upper x
    have := upper y
    have := pos x
    have e := unit (r := x) (by omega)
    rw [delta,show max (delta x-1) (delta y+1) = delta y+1 by omega,right]
    rw [e]; exact congrArg (Body.fork dot) (ih (by omega))

theorem minSize (a : test r f) : 8 ≤ size r := by
  have := need a
  have := upper r
  omega

theorem sharp (a : test r f) (b : size r ≤ 8) : r = right 7 := by
  have := need a
  have := upper r
  exact (maximal (r := r) (by omega)).trans (congrArg right (by omega))

end FrontierResearch.SingleSignalPath
