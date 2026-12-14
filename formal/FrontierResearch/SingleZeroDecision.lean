import FrontierResearch.SingleZeroRight
import FrontierResearch.SingleFinalDecision

/-! With no leading copy and at least two trailing copies, three checks give every projection. The fourth is needed for completeness. -/
namespace FrontierResearch.SingleZeroDecision
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleOneCriterion (Checks)
open SingleBlankReach (Safe)
open SingleBlankDepth (step initial)
open SingleDepth (target)
open SingleHitGrammar (Starts)
open LastBlock (basis)

theorem projections (h : s.m=0) (r : 2 ≤ R s) (v : Checks s) (n : Nat) :
    Represents (basis (row s)) (target n) := by
  rcases SingleOneCriterion.casesD s.w with ⟨i,e⟩|j
  · have t : row s = SingleMany.rule 0 (i+1) s.r := by
      cases s with
      | mk m r w =>
        change m=0 at h
        change w = _ at e
        subst m w
        exact SingleWordDecision.same _ _ _
    rw [t]
    exact (SinglePowers.classify _ _ _).mpr (by unfold R at r;omega) _
  obtain ⟨d⟩ := SingleBlankBase.choose h r j v
  have u := SingleZeroRight.deep d
  have a := SingleOneDepth.consecutive (step d) (SingleBlankDepth.up d 0 (by decide)) (SingleBlankDepth.up d 1 (by decide))
    (SingleWordShift.down d.balance u 0) (initial d.toScope 0)
  exact SingleOneDepth.depths d.balance u a n

theorem criterion (h : s.m=0) (r : 2 ≤ R s) :
    Complete (basis (row s)) ↔ Checks s ∧ Safe s := by
  refine ⟨SingleBlankCriterion.necessary h,?_⟩
  rintro ⟨v,a⟩
  exact (SingleBlankCriterion.projection h r).mpr ⟨v,a,projections h r v _⟩

def accepts (r : Nat) (w : Word) : Bool :=
  SingleFinalDecision.accepts (r+1) w && (!(r == 0) || !SingleHitGrammar.test w)

theorem decision (r : Nat) (w : Word) :
    Complete (basis (row ⟨0,r+1,w⟩)) ↔ accepts r w := by
  apply (criterion rfl (by unfold R;dsimp only;omega)).trans
  rw [accepts,Bool.and_eq_true,← SingleFinalDecision.reflects]
  apply and_congr Iff.rfl
  change (r+1+1=2 → SingleHitGrammar.test w=false) ↔ _
  cases r with
  | succ r => exact ⟨fun _ => rfl,fun _ h => by omega⟩
  | zero =>
    cases g : SingleHitGrammar.test w with
    | false => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
    | true => exact ⟨fun h => by have := h rfl;contradiction,fun h => by contradiction⟩

theorem passes (j : Starts w) : Checks ⟨0,1,w⟩ := by
  induction j with
  | base => exact ⟨rfl,rfl,0,rfl⟩
  | left _ ih =>
    obtain ⟨_,g,i,h⟩ := ih
    exact ⟨rfl,g,i+1,SingleBalance.read (.L (SingleBalance.sound h))⟩
  | @pair w _ ih =>
    obtain ⟨a,g,i,h⟩ := ih
    refine ⟨rfl,?_,i,SingleBalance.read (.D (.L (SingleBalance.sound h)))⟩
    change SingleShortBlock.doubleEnd w=false at a
    change SingleShortBlock.test 1 1 w=false at g
    change SingleShortBlock.test 1 1 (.D (.L w))=false
    rw [SingleShortBlock.test,a,g];rfl

theorem separation (j : Starts w) :
    let c := row ⟨0,1,.L w⟩
    (∀ n, Represents (basis c) (target n)) ∧
    ¬ Represents (basis c) SingleReturn.turn ∧ ¬ SingleOpen.Composition c :=
  ⟨projections rfl (Nat.le_refl _) (passes (.left j)),SingleHitDecision.denied j⟩

end FrontierResearch.SingleZeroDecision
