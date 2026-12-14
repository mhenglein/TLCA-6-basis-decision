import FrontierResearch.SingleBeaconTable

/-! Seven independent operations on state arguments. -/
namespace FrontierResearch.SingleSignalCode
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleMachine (Eqv arg pure)
open SingleOrbitBase (eval read step plug left strip applyK)
open SingleStaged (pad)
open SingleShadowSquare (square)
open SingleShape (Block dot)
local notation "K" => Raw.k
local notation "U" => Raw.u
open SingleBeaconBase

variable {r : Block} {p q x y z v w : Raw} {i j n m h s t : Nat} {xs : List Raw}

inductive Cmd
  | give (m : Nat) (up : Bool)
  | use (up : Bool)
  deriving Repr

def op (up : Bool) : Raw := if up then H else K

def action (z : Raw) : Cmd → Raw
  | .give m u => pad m (op u)
  | .use u => op u ⋄ z

abbrev Code := Nat → Cmd
def Coded (r : Block) (q : Raw) (f : Code) := ∀ j, j ≤ 6 →
  E r (q ⋄ state q j) (action (state q j) (f j))

end FrontierResearch.SingleSignalCode
