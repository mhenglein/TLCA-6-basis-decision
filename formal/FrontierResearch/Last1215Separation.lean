import FrontierResearch.Last1215Interpreter

/-! Ordinary S,K evaluation, with no marked application. The
interpreter succeeds exactly when the source applied to the two
distinct names F,X converts to the bare second name. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open T Parallel Head
open HaltCost (Strict)
open SingleArbitrary1215 (toSteps rawPath dropK feed fill tw reduceTag selectFirst selectLast)
open Cancel (steps_conv)

variable {n h : Nat} {m : CL} {g a b d p q s t x y z : T n}

open SingleTrace (Raw X F interp)
open Diagonal (Eqv numeral)
variable {v w : CL}

def ordinary (m : CL) := interp sk (program m)
def observe (m : CL) := ordinary m ⬝ interp sk F ⬝ interp sk X

theorem strictTimed {s t : T n} {l : Nat} (p : Timed s t (l+1)) : Strict s t := by
  cases p with
  | next m r => exact ⟨_,m,r.path.steps⟩

theorem rawStrict {s t : Raw} (h : SingleTrace.Step sk s t) :
    Strict (interp sk s) (interp sk t) := by
  obtain ⟨_,p⟩ := SingleTrace.simulate h
  exact strictTimed p

theorem applyK (a b : CL) :
    Steps (ordinary (.ap (.ap .k a) b)) (ordinary a) := dropK _ _

theorem applyS (a b x : CL) :
    Strict (ordinary (.ap (.ap (.ap .s a) b) x))
      (ordinary (.ap (.ap a x) (.ap b x))) :=
  rawStrict (.u (a:=program a) (b:=program b) (z:=program x))

theorem congruence (e : Eqv v w) : Conv (ordinary v) (ordinary w) := by
  induction e with
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h g => exact h.trans g
  | ap _ _ h g => exact .ap h g
  | k_rule a b => exact steps_conv (applyK a b)
  | s_rule a b x => exact steps_conv (toSteps (applyS a b x))

theorem equiv (e : Eqv v w) : Conv (observe v) (observe w) :=
  .ap (.ap (congruence e) (.refl _)) (.refl _)

theorem exactly (m : CL) : Accepts m ↔ Conv (observe m) name := by
  refine machine.trans ⟨fun p => steps_conv (rawPath p),fun e => ?_⟩
  exact SingleTrace.bare (p:=SingleExtract.stack (program m) [F,X]) (i:=none) e

theorem same (e : Eqv v w) : Accepts v ↔ Accepts w := by
  rw [exactly,exactly]
  exact ⟨fun t => (equiv e).symm.trans t,fun t => (equiv e).trans t⟩

theorem zeroWins : Accepts (numeral 0) :=
  .push (.take (.push (.push (.split (.take .ok)))))

theorem oneLoses : ¬Accepts (numeral 1) := by
  have h : SingleTrace.Path sk (SingleExtract.stack (program (numeral 1)) [F,X])
      (.ap F (.ap (.ap (program (numeral 0)) F) X)) :=
    .more (.left .u)
      (.more (.left (.left .u))
        (.more (.left (.left (.left .k))) (.more .u (.more (.left .k) .done))))
  intro won
  have y := (steps_conv (rawPath h)).symm.trans ((exactly _).mp won)
  have b := expose_name y
  cases b with | more m => cases m with | left t => cases t

theorem zero (e : Eqv m (numeral 0)) : Accepts m := (same e).mpr zeroWins
theorem one (e : Eqv m (numeral 1)) : ¬Accepts m := fun h => oneLoses ((same e).mp h)

end FrontierResearch.Last1215
