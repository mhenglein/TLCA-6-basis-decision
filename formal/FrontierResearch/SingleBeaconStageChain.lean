import FrontierResearch.SingleBeaconBase

/-! Each H contributes three operands. The middle entries retain the last
operand and each control retains the one immediately before it. -/
namespace FrontierResearch.SingleBeaconStageChain
open SingleTrace SingleStack SingleExtract
open SingleMachine (Eqv arg pure)
open SingleOrbitBase (eval plug left strip applyK)
open SingleStaged (pad)
open SingleShadowSquare (square)
open SingleShape (Block)
open SingleBeaconBase
local notation "K" => Raw.k
local notation "U" => Raw.u

variable {r : Block} {q x y z L Lr : Raw} {i j n t : Nat}

theorem triple (r : Block) (x z : Raw) :
    E r (H ⋄ x ⋄ z) (x ⋄ z ⋄ eval r z ⋄ (K ⋄ x ⋄ z) ⋄ z) :=
  (left (call r K U x) z).trans (fire _ _ _ _)

theorem layers (i j : Nat) (u : E r (q ⋄ z) (pad (3*i+j) x)) :
    E r (state q i ⋄ z) (pad j x) := by
  induction i generalizing j with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,state] using u
  | succ i ih =>
    rw [show 3*(i+1)+j = 3*i+(j+3) by omega] at u
    have d := ih (j+3) u
    exact (triple r _ z).trans (strip (strip (strip d _) _) _)

theorem lastSlot (i : Nat) (u : E r (q ⋄ z) (pad (3*(i+1)-1) x)) :
    E r (state q (i+1) ⋄ z) (x ⋄ z) := by
  rw [show 3*(i+1)-1 = 3*i+2 by omega] at u
  have d := layers i 2 u
  exact (triple r _ z).trans (left (strip (strip d _) _) z)

theorem previous (i : Nat) (u : E r (q ⋄ z) (pad (3*(i+1)-2) K)) :
    E r (state q (i+1) ⋄ z) (state q i) := by
  rw [show 3*(i+1)-2 = 3*i+1 by omega] at u
  have d := layers i 1 u
  apply (triple r (state q i) z).trans
  exact (strip (left (strip d _) _) _).trans (applyK _ _ _)

theorem advance (a : Table r t L Lr) (d : i < t+3) :
    let q := seed L Lr t
    E r (state q i ⋄ state q i) (state q (i+1)) := by
  cases i with
  | zero => exact a.start
  | succ i => exact lastSlot i (a.mid _ (by omega) d)

theorem climb (a : Table r t L Lr) (d : i ≤ t+3) :
    let q := seed L Lr t
    E r (eval (square i) q) (state q i) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    have s := ih (by omega)
    exact (plug s s).trans (advance a d)

theorem terminal (a : Table r t L Lr) :
    let v := state (seed L Lr t) (t+3)
    E r (v ⋄ v) (K ⋄ v) := lastSlot (t+2) a.endS

/-- Once the terminal return is reached, each further pair of
squarings restores it. The block defining the rule remains fixed. -/
theorem alternate (n : Nat) (s : E r (eval (square i) q) x)
    (h : E r (x ⋄ x) (K ⋄ x)) :
    E r (eval (square (i+1+2*n)) q) (K ⋄ x) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact (plug s s).trans h
  | succ n ih =>
    rw [show i+1+2*(n+1) = i+1+2*n+1+1 by omega]
    have d := strip ih (eval (square (i+1+2*n)) q)
    exact (plug d d).trans h

def inputs (v : Raw) (t : Nat) : Nat → List Raw
  | 0 => [v]
  | i+1 => ctrl v t (i+1) :: inputs v t i

theorem descend (a : Table r t L Lr) (d : i ≤ t+3) :
    E r (stack (state (seed L Lr t) i) (inputs (cargo Lr) t i))
      (pad (t-1) (cargo Lr)) := by
  induction i with
  | zero => exact a.returnS
  | succ i ih =>
    have v := previous i (a.controls _ (by omega) d)
    exact (SingleVisible.lift v (inputs (cargo Lr) t i)).trans (ih (by omega))

end FrontierResearch.SingleBeaconStageChain
