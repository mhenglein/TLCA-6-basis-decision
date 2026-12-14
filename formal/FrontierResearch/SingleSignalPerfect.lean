import FrontierResearch.SingleSignalDecision

/-! The seven-command search accepts exactly the odd perfect heights
from seven onwards. Even heights from eight are bases by another table. -/
namespace FrontierResearch.SingleSignalPerfect
open SingleShadowSquare (square height)
open SingleSignalCode (Cmd Code)
open SingleSignalEval (Tag applyOp response combine compute accepts)
open SingleSignalWeight (weight)
open SingleSignalTest (test)
open SingleSignalDecision (check exactCheck)
open SingleBeaconBase (rule)
open LastBlock (basis)

variable {i h : Nat} {f : Code}

/-- The guard counts as one step. Other tags can never recover a
state when only self-application is allowed. -/
def Aligned (h : Nat) : Tag → Prop
  | .value i => i%2 = h%2
  | .guard i => (i+1)%2 = h%2
  | _ => True

theorem shift (b : Bool) (a : i%2 = h%2) : Aligned (h+1) (applyOp b i) := by
  cases b <;> simp [applyOp,Aligned] <;> omega

theorem diagonal (c : Cmd) (a : i%2 = h%2) : Aligned (h+1) (response i i c) := by
  cases c with
  | use b =>
    rw [response]
    split
    · exact shift b a
    trivial
  | give m b =>
    rw [response]
    split
    · trivial
    split
    · exact shift b a
    split
    · rw [Aligned]
      omega
    trivial

theorem next (f : Code) (x : Tag) (a : Aligned h x) :
    Aligned (h+1) (combine f x x) := by
  cases x with
  | unknown => trivial
  | padded m b => cases m <;> cases b <;> trivial
  | guard i =>
    change (i+1)%2 = h%2 at a
    change i%2 = (h+1)%2
    omega
  | value i =>
    rw [combine]
    split
    · exact diagonal _ a
    trivial

theorem aligned (f : Code) (h : Nat) : Aligned h (compute f (square h)) := by
  induction h with
  | zero => exact Eq.refl _
  | succ h ih => exact next f _ ih

theorem odd (a : accepts (square h) f) : h%2=1 := by
  have d := aligned f h
  unfold accepts at a
  split at a
  · rename_i i e
    obtain rfl := of_decide_eq_true a
    rw [e,Aligned] at d
    exact d.symm
  contradiction

def commands : Code
  | 0 => .use true
  | i+1 => .give (3*(i+1)-1) (decide (i+1<6))

theorem alternating (n : Nat) : compute commands (square (7+2*n)) = .guard 6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 7+2*(n+1) = 7+2*n+1+1 by omega,square,square,compute,compute,ih]
    rfl

theorem weightSquare (h : Nat) : weight (square h) = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      change weight (square (h+1)) + 1 = h+1+1
      rw [ih]

theorem works (a : 7 ≤ h) (d : h%2=1) : test (square h) commands := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,weightSquare]
  refine ⟨by omega,?_⟩
  unfold accepts
  rw [show h=7+2*((h-7)/2) by omega,alternating]
  rfl

theorem exactPerfect (h : Nat) : check (square h) ↔ 7 ≤ h ∧ h%2=1 := by
  rw [exactCheck]
  constructor
  · rintro ⟨f,d⟩
    have lower := SingleSignalPath.need d
    rw [height] at lower
    simp only [test,Bool.and_eq_true] at d
    exact ⟨lower,odd d.2⟩
  rintro ⟨a,d⟩
  exact ⟨commands,works a d⟩

theorem even (a : 8 ≤ h) (d : h%2=0) :
    check (square h) = false ∧ Complete (basis (rule (square h))) := by
  refine ⟨?_,SingleBeaconTable.tall (by omega)⟩
  cases e : check (square h) with
  | false => rfl
  | true =>
    have t := (exactPerfect h).mp e
    exfalso
    omega

end FrontierResearch.SingleSignalPerfect
