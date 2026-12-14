import FrontierResearch.SingleSoleShift

/-! With one trailing copy, a positive mixed word needs just one projection after the syntax checks. Excess at least two already suffices. -/
namespace FrontierResearch.SingleSoleCriterion
open T SingleWire SingleLength SingleSpelling
open SingleWord (Word)
open SingleBlankBase (Layers)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data)
open SingleSoleFire (one)
variable {F G : T (n+1) → T (n+1)}
open SingleSoleStages (change)
open SingleSoleBase (Checks)
open SingleOneCriterion (depth threshold)
open SingleNet (Beats)
open SinglePump (Deep)
open LastBlock (basis)

theorem sufficient (c : Data s) (u : Deep (row s)) :
    Complete (basis (row s)) :=
  SingleSoleApply.sufficient c
    (SingleOneDepth.depths c.balance u (SingleSoleShift.reach c u 0))

theorem necessary (m : s.m=0) (r : s.r=0) (u : Complete (basis (row s))) :
    Checks s.w ∧ s.w≠.start := by
  obtain ⟨⟨v,_,b⟩,_⟩ := SingleBlankCriterion.necessary m u
  refine ⟨⟨v,?_,b⟩,?_⟩
  · cases e : SingleShortBlock.test 0 0 s.w with
    | false => rfl
    | true =>
      unfold row at u
      rw [m,r] at u
      exact (SingleShortBlock.reject (by decide) e u).elim
  intro t
  unfold row at u
  rw [m,r,t] at u
  have h := (SinglePowers.classify 0 0 0).mp u
  contradiction

theorem converse (m : s.m=0) (r : s.r=0) (h : Checks s.w) (v : s.w≠.start)
    (f : Data s → Complete (basis (row s))) : Complete (basis (row s)) := by
  rcases SingleOneCriterion.casesD s.w with ⟨i,e⟩|g
  · cases i with
    | zero => exact (v e).elim
    | succ i =>
      unfold row
      rw [m,r,e]
      change Complete (basis (row ⟨0,0,SingleHot.power (i+1)⟩))
      rw [SingleWordDecision.same]
      exact (SinglePowers.classify 0 (i+1) 0).mpr (by omega)
  obtain ⟨c⟩ := SingleSoleBase.choose m r g h
  exact f c

theorem criterion (m : s.m=0) (r : s.r=0) :
    Complete (basis (row s)) ↔ Checks s.w ∧ s.w≠.start ∧ Beats (row s) (J s) (D s+R s) := by
  refine ⟨fun u => ⟨(necessary m r u).1,(necessary m r u).2,
    SingleNet.required u _ _ (positive _)⟩,?_⟩
  rintro ⟨h,v,g⟩
  exact converse m r h v fun c => sufficient c ((SingleWordDepth.criterion c.balance).mpr g)

theorem projection (m : s.m=0) (r : s.r=0) :
    Complete (basis (row s)) ↔ Checks s.w ∧ s.w≠.start ∧
      Represents (basis (row s)) (SingleDepth.target (depth s)) := by
  refine ⟨fun u => ⟨(necessary m r u).1,(necessary m r u).2,u _⟩,?_⟩
  rintro ⟨h,v,g⟩
  exact (criterion m r).mpr ⟨h,v,_,_,SingleNet.bare g,by rw [Nat.sub_zero];exact threshold s⟩

theorem direct (c : Data s) (h : 0<c.d) : Complete (basis (row s)) :=
  sufficient c (SingleWordDepth.direct c.balance (by rw [one c];omega))

end FrontierResearch.SingleSoleCriterion
