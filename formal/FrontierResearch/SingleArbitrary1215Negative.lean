import FrontierResearch.SingleArbitrary1215Translate

/-! One projects a state whose first field is T₁. K would give T₈. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

open Diagonal (Eqv numeral)
open Cancel (steps_conv)

theorem tagDistinct : ¬ Conv (tw 1 : T 2) (tw 8) := by
  intro h
  let X : T 2 := var none
  have h₀ := Conv.ap (Conv.ap (Conv.ap h (.refl k)) (.refl X)) (.refl k)
  have a : Steps (tw 1 ⬝ k ⬝ X ⬝ k) X :=
    (fill (dropK k k) [X,k]).trans (dropK X k)
  have b : Steps (tw 8 ⬝ k ⬝ X ⬝ k) (tw 5) := reduceTag [k,X,k] 5
  have v : Conv (tw 5) X := (steps_conv b).symm.trans (h₀.symm.trans (steps_conv a))
  have u := expose_name ((k_one (tw 4)).symm.trans v)
  cases u with | more m _ => cases m

theorem stateDistinct {g : T 2} (h : Acts m g) :
    ¬ Conv (mkState g 1 k) k := by
  intro v
  have e := steps_conv (toSteps (readA h (tw 1) k))
  exact tagDistinct (e.symm.trans (Conv.ap v (.refl (tw 7))))

theorem one (e : Eqv m (numeral 1)) : ¬ Complete (input m) := by
  intro ok
  let g := ruleTerm m 2
  have h := acts m 2
  have eq := (advanceLeft g (respect h (e.app_right .k)) k).trans
    (num1 h (translate g .k) k)
  exact stateDistinct h ((eq.trans (steps_conv (toSteps (run0 h k k)))).symm.trans
    (necessary ok))

theorem negative : ¬ Complete (input (numeral 1)) := one (.refl _)

end FrontierResearch.SingleArbitrary1215
