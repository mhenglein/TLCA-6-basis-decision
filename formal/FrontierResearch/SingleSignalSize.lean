import FrontierResearch.SingleSignalTest

/-! Indices for the two outputs that still contain states. -/
namespace FrontierResearch.SingleSignalSize
open SingleShape (Block)
open SingleSignalCode SingleSignalEval
open SingleLeaf (size)

def index : Tag → Nat
  | .value i => i
  | .guard i => i+1
  | _ => 0

theorem pos (r : Block) : 1 ≤ size r := by
  induction r with
  | leaf => exact Nat.le_refl _
  | fork x y l _ => rw [size];omega

theorem operate (b : Bool) (j : Nat) : index (applyOp b j) ≤ j+1 := by
  cases b <;> simp [applyOp,index]

theorem bound (i j : Nat) (c : Cmd) : index (response i j c) ≤ max (i-1) (j+1) := by
  have h := operate
  cases c with
  | use up =>
    rw [response]; split
    · have := h up j; omega
    exact Nat.zero_le _
  | give m up =>
    rw [response]
    split
    · exact Nat.zero_le _
    split
    · have := h up j; omega
    split
    · rw [index]; omega
    exact Nat.zero_le _

theorem join (a b : Tag) (f : Code) :
    index (combine f a b) ≤ max (index a-1) (index b+1) := by
  cases a with
  | unknown => exact Nat.zero_le _
  | guard i => simp [combine,index];omega
  | padded n up =>
    cases n with
    | succ n => exact Nat.zero_le _
    | zero =>
      cases b with
      | value j => cases up <;> simp [combine,applyOp,index]
      | _ => cases up <;> exact Nat.zero_le _
  | value i =>
    cases b with
    | value j =>
      rw [combine]
      split
      · exact bound _ _ _
      exact Nat.zero_le _
    | _ => exact Nat.zero_le _

end FrontierResearch.SingleSignalSize
