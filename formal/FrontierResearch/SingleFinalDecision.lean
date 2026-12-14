import FrontierResearch.SingleFinalExit

/-! One leading copy and at least two trailing. The projection in the previous criterion is automatic at every positive total. -/
namespace FrontierResearch.SingleFinalDecision
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleOneCriterion (Checks necessary)
open SingleBalance (score)
open LastBlock (basis)

theorem complete (e : SingleFinalFlow.End s) : Complete (basis (row s)) := by
  obtain ⟨p,u,t⟩ := SingleFinalExit.action e (C s+D s+R s+1)
  have q : D s+R s < J s*(C s+D s+R s+1-C s) :=
    Nat.le_trans (show D s+R s+1 ≤ C s+D s+R s+1-C s by omega)
      (Nat.le_mul_of_pos_left _ (positive _))
  exact SingleOneCriterion.sufficient e.v (SingleWordDepth.deepen e.v.balance u t q)

theorem criterion (h : s.m=1) (r : 2 ≤ R s) :
    Complete (basis (row s)) ↔ Checks s := by
  refine ⟨necessary h,?_⟩
  intro u
  rcases SingleOneCriterion.casesD s.w with ⟨i,q⟩|j
  · have t : row s = SingleMany.rule 1 (i+1) s.r := by
      cases s with
      | mk m r w =>
        change m = 1 at h
        change w = _ at q
        subst m w
        exact SingleWordDecision.same _ _ _
    rw [t]
    exact (SinglePowers.classify _ _ _).mpr (by omega)
  obtain ⟨x,y,d,b⟩ := u
  obtain ⟨a,z⟩ := SingleOneTail.route _ _ x y
  obtain ⟨v⟩ := SingleOneGain.choose h z j (SingleBalance.sound b)
  rcases SingleOneTail.ends z with ⟨_,e⟩|e|⟨_,e⟩
  · obtain ⟨g⟩ := SingleFinalFlow.existsEnd v r e
    exact complete g
  · exact (j 0 e).elim
  · exact SingleRackProgram.complete v r e

def accepts (r : Nat) (w : Word) : Bool :=
  match score w with
  | some (_+1) => !SingleShortBlock.doubleEnd w && !SingleShortBlock.test 1 r w
  | _ => false

theorem reflects (r : Nat) (w : Word) : Checks ⟨1,r,w⟩ ↔ accepts r w := by
  unfold Checks accepts
  dsimp only
  cases e : score w with
  | none =>
    constructor
    · rintro ⟨_,_,_,h⟩;cases h
    · intro h;contradiction
  | some n =>
    cases n with
    | zero =>
      constructor
      · rintro ⟨_,_,_,h⟩;cases h
      · intro h;contradiction
    | succ n =>
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,n,rfl⟩⟩

theorem decision (r : Nat) (w : Word) :
    Complete (basis (row ⟨1,r+1,w⟩)) ↔ accepts (r+1) w :=
  (criterion rfl (by unfold R;dsimp only;omega)).trans (reflects _ _)

end FrontierResearch.SingleFinalDecision
