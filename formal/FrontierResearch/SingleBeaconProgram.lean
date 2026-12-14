import FrontierResearch.SingleBeaconFront
import FrontierResearch.SingleBeaconStageChain

/-! Program the state arguments in the last slots of the list. -/
namespace FrontierResearch.SingleBeaconProgram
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

def seat (h i : Nat) (p : Raw) :=
  (width h-3*i,val (width h) (width h-3*i) (3*i-1) p)

def ramp (h : Nat) : Nat → List (Nat × Raw)
  | 0 => [(width h,kick (width h))]
  | n+1 => seat h (n+1) H :: ramp h n

def control (h j i : Nat) := (j,val (width h) j (3*i-2) K)

def tail (h t : Nat) :=
  (width h-36,stop (width h) (width h-36)) ::
  control h (width h-33) 3 ::
  seat h (t+3) K :: ramp h (t+2)

def requests (h t : Nat) :=
  control h 29 1 :: control h 42 (t+1) :: control h 53 (t+2) ::
  (dist h+1,val (width h) (dist h+1) (width h-1) K) ::
  control h (offset h-24) 2 :: control h (offset h) (t+3) ::
  (if t=4 then control h (width h-h-47) 4 :: tail h t else tail h t)

abbrev SetUp (r : Block) (h t : Nat) (L : Raw) :=
  Layout r (J h) (B h) L (width h) (requests h t)

theorem inside (g : (j,p) ∈ tail h t) : (j,p) ∈ requests h t := by
  unfold requests
  split <;> simp only [List.mem_cons] <;> repeat' (first | exact g | right)

theorem slope (h n : Nat) : (width h,kick (width h)) ∈ ramp h n := by
  induction n with
  | zero => exact .head _
  | succ n ih => exact .tail _ ih

theorem onRamp (a : 1 ≤ i) (b : i ≤ n) (h : Nat) : seat h i H ∈ ramp h n := by
  induction n with
  | zero => exfalso; omega
  | succ n ih =>
    by_cases e : i=n+1
    · subst i; exact .head _
    exact .tail _ (ih (by clear ih;omega))

theorem onJ (d : SetUp r h t L) (y : Raw) :
    E r (arm L y ⋄ J h) (pad (width h-1) K) := by
  have e : Hits r h (J h) (dist h+1) :=
    spend (selfJ r h) [eval r (J h),B h,J h,U ⋄ (K ⋄ B h) ⋄ J h]
      (by simp; unfold dist; omega)
  exact output d e (by unfold dist; omega) (by unfold dist width;omega)
    (.tail _ (.tail _ (.tail _ (.head _)))) y

theorem onState (d : SetUp r h t L) (y : Raw) (b : i ≤ 7) :
    Hits r h (state (arm L y) i) (width h-3*i) := by
  have g := onJ d y
  rw [show width h-1 = 3*i+(width h-3*i-1) by unfold width;omega] at g
  exact spend (SingleBeaconStageChain.layers i _ g)
    [eval r (J h),B h,J h,U ⋄ (K ⋄ B h) ⋄ state (arm L y) i]
    (by simp; unfold width;omega)

theorem start (d : SetUp r h t L) (y : Raw) :
    E r (arm L y ⋄ arm L y) (H ⋄ arm L y) := by
  have e := onState d y (i := 0) (by omega)
  rw [Nat.mul_zero,Nat.sub_zero,state] at e
  have g : (width h,kick (width h)) ∈ requests h t :=
    inside (.tail _ (.tail _ (.tail _ (slope _ _))))
  apply (dispatch (p := H) (n := 1) d e (by unfold width;omega) (by omega) g y).trans
  exact left (applyK _ _ _) _

theorem active (d : SetUp r h t L) (y : Raw) (b : i ≤ 7) (e : seat h i p ∈ tail h t) :
    E r (arm L y ⋄ state (arm L y) i) (pad (3*i-1) p) :=
  output d (onState d y b) (by unfold width;omega) (by omega) (inside e) y

end FrontierResearch.SingleBeaconProgram
