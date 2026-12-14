import FrontierResearch.SingleSignalControl
import FrontierResearch.SingleSignalEval

/-! A computable sufficient test for any second leading block and a supplied table. -/
namespace FrontierResearch.SingleSignalTest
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

open SingleSignalControl (descend)
open SingleBeaconStage (probe openArm)
open SingleSignalEval (accepts sound)

theorem recover (d : Loaded r h f L) (a : Gate r h) (u : Return r 3 L (Lr h)) :
    E r (G 3 L ⋄ R h) (pad 2 (R h)) :=
  (deliver r L (Lr h) (.inl rfl)).trans
    ((pass (resolve u) (SingleBeaconStageChain.inputs (R h) 3 6)).trans
      (descend d a (Nat.le_refl _)))

theorem roll (h : Nat) (c : pure L) (e : E r (G 3 L ⋄ R h) (pad 2 (R h))) :
    Reaches r F (R h) := by
  have o := SingleBeaconStageSend.clean (.inl rfl) c (t := 3)
  have finish : Reaches r (pad 2 (U ⋄ pad 5 F)) (R h) := ⟨U ⋄ Lr h,cleanR h,.refl _⟩
  have k {x : Raw} : Reaches r (K ⋄ x) (R h) → Reaches r x (R h) :=
    SingleBeaconStageSend.two o e rfl
  exact k (k (k (k (k (SingleBeaconStageSend.two o e (f:=U) rfl (k (k finish)))))))

theorem close (a : Reaches r F (R h)) : Complete (basis (rule r)) := by
  obtain ⟨p,c,u⟩ := a
  apply (SingleCriterion.trace (form r)).mpr
  have cl : pure (probe p) := cleanW c rfl
  refine ⟨.inl rfl,probe p,SingleMachine.closed cl,bare ?_⟩
  let v := pad 25 K
  have e := (call r p (A v) F).trans (left (arg _ u) F)
  have g := e.trans (left (openArm r v (R h)) F)
  exact (left (left g X) X).trans (strip (strip (strip (strip (decode r h) _) _) _) _)

theorem positive (g : Good (weight r)) (a : accepts r f) : Complete (basis (rule r)) := by
  obtain ⟨L,c,d⟩ := existsL r g f
  have z := sound (install d (pad 3 (R (weight r)))) a
  exact close (roll _ c (recover d (gate g) z))

def test (r : Block) (f : Code) :=
  let h := weight r
  decide (2 ≤ h) && accepts r f

theorem complete (a : test r f) : Complete (basis (rule r)) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at a
  exact positive a.1 a.2

end FrontierResearch.SingleSignalTest
