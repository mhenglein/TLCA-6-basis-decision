import FrontierResearch.SingleBeaconStageSend

/-! The dispatch table and a single return equation give a closed probe.
For a perfect second block the return follows by two-step alternation. -/
namespace FrontierResearch.SingleBeaconStage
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
open SingleBeaconStageChain (climb terminal alternate)
open SingleBeaconStageSend (Return cleanW nine)
open LastBlock (basis)

theorem openArm (r : Block) (x y : Raw) : E r (A x ⋄ y) (y ⋄ x ⋄ y) := by
  apply (fire r (K ⋄ x) K y).trans
  apply (left (left (applyK _ _ _) _) _).trans
  exact left (arg y (applyK _ _ _)) y

def probe (p : Raw) := W p (A (pad 25 K))

theorem project (a : Table r t L Lr) {p : Raw} (u : E r (p ⋄ F) (cargo Lr)) :
    E r (probe p ⋄ F ⋄ X ⋄ X) F := by
  let v := pad 25 K
  have f := (call r p (A v) F).trans (left (arg _ u) F)
  have g := f.trans (left (openArm r v (cargo Lr)) F)
  exact (left (left g X) X).trans (strip (strip (strip (strip a.dec _) _) _) _)

/-- This form only needs the return on the actual seed. -/
theorem ofReturn (a : Table r t L Lr) (d : t=3 ∨ t=4) (h : Return r t L Lr) :
    Complete (basis (rule r)) := by
  obtain ⟨p,o,u⟩ := nine a d h
  apply (SingleCriterion.trace (form r)).mpr
  have cl : pure (probe p) := cleanW o rfl
  exact ⟨.inl rfl,probe p,SingleMachine.closed cl,bare (project a u)⟩

/-- A sufficient condition for any second block. The initial climb
and the last self-application are both supplied by the table. -/
theorem fromChain (a : Table r t L Lr) (d : t=3 ∨ t=4)
    (h : ∀ q v, E r (eval (square (t+3)) q) v → E r (v ⋄ v) (K ⋄ v) →
      E r (eval r q) (K ⋄ v)) :
    Complete (basis (rule r)) :=
  ofReturn a d (h _ _ (climb a (Nat.le_refl _)) (terminal a))

theorem complete {h : Nat} (a : Table (square h) t L Lr) (d : t=3 ∨ t=4)
    (size : h=t+3+1+2*n) : Complete (basis (rule (square h))) := by
  subst h
  exact fromChain a d (fun _ _ s v => alternate n s v)

end FrontierResearch.SingleBeaconStage
