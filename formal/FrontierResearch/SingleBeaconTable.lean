import FrontierResearch.SingleBeaconBuild
import FrontierResearch.SingleBeaconStageTree

/-! Resolve the table and discharge the closed basis criterion. -/
namespace FrontierResearch.SingleBeaconTable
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
open SingleBeaconProgram
open SingleBeaconSlot (slots Spaced Gap)

open LastBlock (basis)

theorem controls (d : SetUp r h t L) (a : Fits r h) (b : t=3 ∨ t=4)
    (i : Nat) (l : 1 ≤ i) (u : i ≤ t+3) (y : Raw) :
    E r (arm L y ⋄ ctrl (R h) t i) (pad (3*i-2) K) := by
  unfold ctrl
  split
  · have c : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases c with rfl|rfl|rfl|rfl
    · exact output d (SingleBeaconFront.one a) (by omega) (by unfold width;omega)
        (.head _) y
    · exact output d (SingleBeaconFront.two r h) (by unfold offset;omega)
        (by unfold offset width;omega) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) y
    · exact output d (SingleBeaconFront.three r h) (by unfold width;omega) (by omega)
        (inside (.tail _ (.head _))) y
    · have e : t=4 := by omega
      subst t
      exact output d (SingleBeaconFront.four a) (by unfold width;omega) (by omega)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) y
  have c : i=t+1 ∨ i=t+2 ∨ i=t+3 := by omega
  rcases c with rfl|rfl|rfl
  · rw [Nat.sub_self]
    exact output d (SingleBeaconFront.first a _) (by omega) (by unfold width;omega)
      (.tail _ (.head _)) y
  · rw [show t+2-(t+1)=1 by omega]
    exact output d (SingleBeaconFront.second a _) (by omega) (by unfold width;omega)
      (.tail _ (.tail _ (.head _))) y
  · rw [show t+3-(t+1)=2 by omega]
    exact output d (SingleBeaconFront.third r h _) (by unfold offset;omega)
      (by unfold offset width;omega) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) y

theorem finish (d : SetUp r h t L) (b : t=3 ∨ t=4) :
    E r (arm L (pad t (R h)) ⋄ R h) (pad (t-1) (R h)) := by
  have e := dispatch (p := K) (n := 0) d (SingleBeaconFront.zero r h)
    (by unfold width;omega) (by omega) (inside (.head _)) (pad t (R h))
  exact e.trans ((applyK _ _ _).trans (less (.refl _) _ (m := t) (by omega)))

theorem realize (b : t=3 ∨ t=4) (a : Fits r h) : ∃ L M, Table r t L M := by
  obtain ⟨L,c,d⟩ := SingleBeaconBuild.program r b a.size
  refine ⟨L,Lr h,c,cleanR _,decode _ _,start d _,?_,?_,?_,finish d b⟩
  · intro i l g
    exact active d _ (by omega) (.tail _ (.tail _ (.tail _ (onRamp l (by omega) _))))
  · exact active d _ (by omega) (.tail _ (.tail _ (.head _)))
  · exact fun i l g => controls d a b i l g _

theorem irregular (a : SingleBeaconStageTree.Root (t+3) r) (b : t=3 ∨ t=4) :
    Complete (basis (rule r)) :=
  SingleBeaconStageTree.complete a b (fun _ g => realize b g)

theorem tall (g : 7 ≤ h) : Complete (basis (rule (square h))) := by
  have s : Start (square h) h := by
    cases h with
    | zero => exfalso; omega
    | succ i => exact SingleBeaconStageTree.squareStart i
  have e : ∃ t n, (t=3 ∨ t=4) ∧ h=t+3+1+2*n := by
    by_cases d : h%2=0
    · exact ⟨4,(h-8)/2,.inr rfl,by omega⟩
    exact ⟨3,(h-7)/2,.inl rfl,by omega⟩
  obtain ⟨t,n,b,w⟩ := e
  obtain ⟨_,_,a⟩ := realize b (SingleBeaconGate.check s g)
  exact SingleBeaconStage.complete a b w

end FrontierResearch.SingleBeaconTable
