import FrontierResearch.First1215Index

/-! Literal indices in the fixed family, including the empty iteration.
No evaluation of the expanded rule is required. -/
namespace FrontierResearch.First1215
open Diagonal Bracket Bracket.E
open SingleArbitrary1215 (series selfInput atConstant)

theorem emptyIncomplete : ¬ question 0 := by
  intro pos
  have ok := (atSeries 0).mp pos
  let g := ruleTerm (series 0) 2
  have h := acts (series 0) 2
  have v : Eqv (.ap (series 0) .k) .k :=
    ((selfInput .k).app_right .k).trans (.k_rule _ _)
  have y := (advanceLeft g (respect h v) k).trans (Cancel.steps_conv (toSteps (run0 h k k)))
  exact stateDistinct h (y.symm.trans (necessary ok))

theorem exampleComplete : question 42 := by
  have e : encode (.ap .k (numeral 0)) = 42 := rfl
  rw [← e,atSeries]
  exact zero (atConstant _)

end FrontierResearch.First1215
