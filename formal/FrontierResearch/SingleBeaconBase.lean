import FrontierResearch.SingleRightFilter

/-! A dispatch table for a leaf followed by a large perfect block. -/
namespace FrontierResearch.SingleBeaconBase
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleMachine (Eqv arg pure)
open SingleOrbitBase (eval read step plug left strip applyK)
open SingleStaged (pad)
open SingleShadowSquare (square)
open SingleShape (Block dot)
local notation "K" => Raw.k
local notation "U" => Raw.u


def form (r : Block) : SingleTail.Form := ⟨true,[dot,r],[],dot,[]⟩
abbrev rule (r : Block) := SingleTail.row (form r)
abbrev E (r : Block) := Eqv (rule r)
def W (f g : Raw) := U ⋄ f ⋄ pad 2 g
def A (v : Raw) := U ⋄ (K ⋄ v) ⋄ K
def H := W K U
def pick := U ⋄ K ⋄ (K ⋄ K)
def arm (L y : Raw) := W L (U ⋄ y)
def cargo (Lr : Raw) := arm Lr (pad 5 F)
def seed (L Lr : Raw) (t : Nat) := arm L (pad t (cargo Lr))
def state (q : Raw) : Nat → Raw
  | 0 => q
  | i+1 => H ⋄ state q i
def ctrl (v : Raw) (t i : Nat) :=
  if i ≤ t then pad i v else pad (i-(t+1)) (U ⋄ pad t v)

structure Table (r : Block) (t : Nat) (L Lr : Raw) : Prop where
  cleanL : pure L
  cleanR : pure Lr
  dec : E r (cargo Lr ⋄ pad 25 K) (pad 4 F)
  start : E r (seed L Lr t ⋄ seed L Lr t) (H ⋄ seed L Lr t)
  mid : ∀ i, 1 ≤ i → i < t+3 →
    E r (seed L Lr t ⋄ state (seed L Lr t) i) (pad (3*i-1) H)
  endS : E r (seed L Lr t ⋄ state (seed L Lr t) (t+3)) (pad (3*(t+3)-1) K)
  controls : ∀ i, 1 ≤ i → i ≤ t+3 →
    E r (seed L Lr t ⋄ ctrl (cargo Lr) t i) (pad (3*i-2) K)
  returnS : E r (seed L Lr t ⋄ cargo Lr) (pad (t-1) (cargo Lr))

theorem fire (r : Block) (a b z : Raw) :
    E r (U ⋄ a ⋄ b ⋄ z) (b ⋄ z ⋄ eval r z ⋄ (a ⋄ z) ⋄ z) := by
  rw [← read a b]
  exact SingleLive.equation .u

theorem call (r : Block) (f g z : Raw) :
    E r (W f g ⋄ z) (g ⋄ (f ⋄ z) ⋄ z) := by
  apply (fire _ _ _ _).trans
  exact left (left (strip (applyK _ _ _) _) _) _

end FrontierResearch.SingleBeaconBase
