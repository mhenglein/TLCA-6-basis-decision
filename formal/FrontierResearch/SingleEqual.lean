import FrontierResearch.SingleEval
import FrontierResearch.SingleEven

/-! The exceptional positive even count m=2 uses a different closed
program, certified by a finite raw path. Combine all leading counts. -/
namespace FrontierResearch.SingleEqual
open SingleTrace
open SingleSeries (rule)
open LastBlock (basis)

def pad (p : Raw) : Nat → Raw
  | 0 => p
  | i+1 => .k ⋄ pad p i

def W (a b : Raw) := .u ⋄ a ⋄ pad b 2

def pre (p : Raw) : Nat → Raw
  | 0 => p
  | i+1 => W .k (pre p i)

def L := W (W .k (.u ⋄ pad .k 3)) (.u ⋄ pad .u 16)
def g := Raw.u ⋄ pad .k 10
def mid := W .u (pre (W (.u ⋄ L) (W .u .k)) 2)
def witness := pre (W g (pre mid 8)) 6

set_option maxRecDepth 5000 in
theorem small : SingleProbe.Test (rule 2 1) 2 :=
  SingleEval.test _ witness 1600 2 rfl rfl

theorem two : Complete (basis (rule 2 1)) := (SingleCriterion.earlier 2 0 0).mpr small

theorem complete (m : Nat) : Complete (basis (rule m 1)) ↔ 0 < m := by
  constructor
  · intro h
    cases m with
    | zero => exact False.elim (SinglePath.odd rfl h)
    | succ _ => exact Nat.succ_pos _
  intro pos
  by_cases odd : m % 2 = 1
  · exact SingleOdd.complete m odd
  by_cases e : m = 2
  · subst m; exact two
  exact SingleEven.complete (by omega) (by omega)

end FrontierResearch.SingleEqual
