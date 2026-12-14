import FrontierResearch.SingleSignalCode

/-! A syntactic weight counts the erasures after J J in every nonleaf block. -/
namespace FrontierResearch.SingleSignalWeight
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

def weight : Block → Nat
  | .leaf _ => 0
  | .fork (.leaf _) (.leaf _) => 1
  | .fork (.leaf _) (.fork a b) => weight (.fork a b) + 11
  | .fork (.fork a b) _ => weight (.fork a b) + 1

def Good (h : Nat) := 2 ≤ h

theorem nonzero (x z : Block) : 0 < weight (.fork x z) := by
  cases x <;> cases z <;> simp only [weight] <;> omega

theorem effect (r : Block) (h : Nat) (s : Block) (a : 0 < weight s) (b : weight s ≤ h) :
    E r (eval s (J h)) (pad (dist h+1-weight s) K) := by
  induction s with
  | leaf => simp [weight] at a
  | fork l y ih jh =>
    cases l with
    | leaf i =>
      cases i
      · cases y with
        | leaf i =>
          cases i
          · change E r (J h ⋄ J h) (pad (dist h + 1 - 1) K)
            rw [Nat.add_sub_cancel]
            exact selfJ _ _
          · rename_i x; cases x
        | fork x y =>
          simp only [weight] at b ⊢
          exact elevenK r h (jh (nonzero _ _) (by omega)) (by unfold dist;omega)
      · rename_i x; cases x
    | fork x z =>
      simp only [weight] at b ⊢
      exact less (ih (nonzero _ _) (by omega)) (eval y _) (by unfold dist;omega)

def Gate (r : Block) (h : Nat) := E r (eval r (J h)) (pad 54 K)

theorem gate (g : Good (weight r)) : Gate r (weight r) := by
  unfold Good at g
  have a := effect r (weight r) r (by omega) (by omega)
  rw [show dist (weight r)+1-weight r=54 by unfold dist;omega] at a
  exact a

end FrontierResearch.SingleSignalWeight
