import FrontierResearch.SingleUnitAction
import FrontierResearch.SingleDualDecision

/-! Decision for zero leading and one trailing copy, followed by the combined decision for every literal word with a positive trailing count. -/
namespace FrontierResearch.SingleUnitDecision
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleSoleBase (Checks)
open SingleShortBlock (test doubleEnd)
open LastBlock (basis)

theorem criterion (m : s.m=0) (r : s.r=0) :
    Complete (basis (row s)) ↔ Checks s.w ∧ s.w≠.start := by
  refine ⟨SingleSoleCriterion.necessary m r,fun ⟨h,v⟩ => ?_⟩
  apply SingleSoleCriterion.converse m r h v
  intro d
  by_cases g : d.d=0
  · exact SingleSoleCriterion.sufficient d (SingleUnitAction.deep ⟨d,g⟩)
  exact SingleSoleCriterion.direct d (by omega)

def longer : Word → Bool
  | .start => false
  | _ => true

def accepts (w : Word) : Bool :=
  match SingleBalance.score w with
  | some (_+1) => (!doubleEnd w && !test 0 0 w) && longer w
  | _ => false

theorem decision (w : Word) : Complete (basis (row ⟨0,0,w⟩)) ↔ accepts w := by
  apply (criterion rfl rfl).trans
  have h : w≠.start ↔ longer w := by cases w <;> simp [longer]
  change Checks w ∧ w≠.start ↔ _
  unfold Checks accepts
  rw [h]
  cases e : SingleBalance.score w with
  | none =>
    constructor
    · rintro ⟨⟨_,_,_,t⟩,_⟩;cases t
    · intro t;contradiction
  | some i =>
    cases i with
    | zero =>
      constructor
      · rintro ⟨⟨_,_,_,t⟩,_⟩;cases t
      · intro t;contradiction
    | succ i =>
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact and_congr ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,i,rfl⟩⟩ Iff.rfl

/-- Inputs are the leading count and the predecessor of the physical trailing count. -/
def literal : Nat → Nat → Word → Bool
  | 0, 0, w => accepts w
  | 0, r+1, w => SingleZeroDecision.accepts r w
  | 1, r, w => SingleFinalDecision.accepts r w
  | _+2, _, w => SingleWordDecision.accepts w

theorem all (m r : Nat) (w : Word) :
    Complete (basis (row ⟨m,r,w⟩)) ↔ literal m r w := by
  match m,r with
  | 0,0 => exact decision w
  | 0,r+1 => exact SingleZeroDecision.decision r w
  | 1,r => exact SingleDualDecision.decision r w
  | m+2,r => exact SingleWordDecision.decision m r w

end FrontierResearch.SingleUnitDecision
