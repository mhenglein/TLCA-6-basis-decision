import FrontierResearch.SingleSignalProgram

/-! Recover the six controls using only the response of the block on J. -/
namespace FrontierResearch.SingleSignalControl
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

open SingleBeaconList
variable {r : Block} {p q x y z v w : Raw} {i j n m h s t : Nat} {xs : List Raw}
open SingleBeaconPlain
open SingleBeaconGate
open SingleBeaconFront (Hits)
variable {L : Raw} {req : List (Nat × Raw)}
open SingleSignalCode
open SingleBeaconSlot (slots Spaced Gap)
variable {f : Code}
open SingleSignalWeight
open SingleSignalProgram
open SingleBeaconFront (oneAt firstAt secondAt)
open SingleBeaconStageChain (previous inputs)
open SingleBeaconStageSend (Return Reaches deliver resolve cleanW G)
open LastBlock (basis)

theorem finish (d : Loaded r h f L) : E r (arm L (pad 3 (R h)) ⋄ R h) (pad 2 (R h)) := by
  have e := dispatch (p := K) (n := 0) d (SingleBeaconFront.zero r h)
    (by unfold width;omega) (by omega) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (pad 3 (R h))
  exact e.trans ((applyK _ _ _).trans (applyK _ _ _))

theorem controls (d : Loaded r h f L) (a : Gate r h) (l : 1 ≤ i) (g : i ≤ 6) (y : Raw) :
    E r (arm L y ⋄ ctrl (R h) 3 i) (pad (3*i-2) K) := by
  have c : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl
  · exact output d (oneAt a) (by omega) (by unfold width;omega) (.head _) y
  · exact output d (SingleBeaconFront.two r h) (by unfold offset;omega)
      (by unfold offset width;omega) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) y
  · exact output d (SingleBeaconFront.three r h) (by unfold width;omega) (by omega)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) y
  · exact output d (firstAt a (pad 3 (R h))) (by omega) (by unfold width;omega)
      (.tail _ (.head _)) y
  · exact output d (secondAt a (pad 3 (R h))) (by omega) (by unfold width;omega)
      (.tail _ (.tail _ (.head _))) y
  · exact output d (SingleBeaconFront.third r h (pad 3 (R h))) (by unfold offset;omega)
      (by unfold offset width;omega) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) y

theorem descend (d : Loaded r h f L) (a : Gate r h) (g : i ≤ 6) :
    E r (stack (state (seed L (Lr h) 3) i) (inputs (R h) 3 i)) (pad 2 (R h)) := by
  induction i with
  | zero => exact finish d
  | succ i ih =>
    have v := previous i (controls d a (by omega) g (pad 3 (R h)))
    exact (pass v (inputs (R h) 3 i)).trans (ih (by omega))

end FrontierResearch.SingleSignalControl
