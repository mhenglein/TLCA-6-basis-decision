import FrontierResearch.SingleDualAction

/-! One leading copy and any positive number of trailing copies. The three word checks decide completeness with K for all closed pure targets under β. -/
namespace FrontierResearch.SingleDualDecision
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleOneCriterion (Checks necessary direct)
open SingleFinalDecision (accepts reflects)
open SingleDualBase (Case tail)
open LastBlock (basis)

theorem one (h : s.m=1) (r : s.r=0) : Complete (basis (row s)) ↔ Checks s := by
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
  cases d with
  | succ d => exact direct h x y b (by rw [R,r];omega)
  | zero =>
    have t := SingleBalance.sound b
    obtain ⟨a,z⟩ := SingleOneTail.route _ _ x y
    obtain ⟨v⟩ := SingleOneGain.choose h z j t
    exact SingleDualAction.complete ⟨v,r,t,tail v.route t⟩

theorem criterion (h : s.m=1) : Complete (basis (row s)) ↔ Checks s := by
  by_cases r : s.r=0
  · exact one h r
  exact SingleFinalDecision.criterion h (by unfold R;omega)

theorem decision (r : Nat) (w : Word) :
    Complete (basis (row ⟨1,r,w⟩)) ↔ accepts r w :=
  (criterion rfl).trans (reflects _ _)

end FrontierResearch.SingleDualDecision
