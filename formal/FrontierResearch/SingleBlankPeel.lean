import FrontierResearch.SingleBlankChoice

/-! All noninitial layers can be removed with two spare operands. The gain of each such step is nonnegative. -/
namespace FrontierResearch.SingleBlankPeel
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleOneLoad (C)
open SingleOneTail (Route base)
open SingleSeries (list old_pad)
open SingleMany (first more operands carry)
open SingleBalance (Balanced)
open SingleHot (HasD)
open SingleTail (shift)

open SingleBlankBase (Layers Scope Data B eval rank encode count noLead low)
variable {s : Spec} {v : Layers} {w : Word} {a p x y z u : T n}

open SingleBlankTrigger (Acts cost fire basic trigger single range scale)

open SingleBlankLayer (acts inc width)

open SingleBlankChoice (selectAt forward fixed gain leading seed tip oldForward oldAt)

theorem peel (c : Scope s) (v : Layers) (e : Added (eval s x v ⬝ selectAt s p v) i y)
    (m : 2 ≤ i) : Added (U s ⬝ x ⬝ p) (i+gain s v) y := by
  have r := c.r
  induction v generalizing i with
  | seed => exact e
  | one v ih =>
    rw [gain,show i+(gain s v+(R s-2))=R s+(i-2)+gain s v by omega]
    apply ih _ (by omega)
    rw [show i=i-2+1+1 by omega] at e
    obtain ⟨z,t⟩ := strip e
    obtain ⟨u,b⟩ := strip t
    exact merge (SingleBlankChoice.atA c _ _ z u) b
  | both v ih =>
    rw [gain]
    rw [selectAt,eval] at e
    by_cases h : R s=2
    · rw [if_pos h] at e ⊢
      rw [show i+(gain s v+2)=2+i+gain s v by omega]
      exact ih (merge (SingleBlankChoice.atTwo c (acts c v x) h _) e) (by omega)
    rw [if_neg h] at e ⊢
    rw [show i+(gain s v+(R s-1))=R s+(i-1)+gain s v by omega]
    apply ih _ (by omega)
    rw [show i=i-1+1 by omega] at e
    obtain ⟨z,t⟩ := strip e
    exact merge (SingleBlankChoice.atB c (acts c v x) (by omega) _ z) t

def stop (s : Spec) (j : Nat) : T n := if j=0 then pad (R s) k else pad s.r k

theorem finish (c : Scope s) (j : Nat) (a : j ≤ 1) (h : 2 ≤ i)
    (e : Added (U s ⬝ x ⬝ stop s j) i y) : Added x (i-2+j) y := by
  rw [show i=i-2+1+1 by omega] at e
  obtain ⟨z,t⟩ := strip e
  cases j with
  | zero =>
    obtain ⟨u,b⟩ := strip t
    exact shift ((Conv.ap (tip c k x z) (.refl u)).trans (k_two _ _)) b
  | succ j =>
    have m : j=0 := by omega
    subst j
    exact shift ((seed c k x z).trans (k_two _ _)) t

def phase (s : Spec) (p x : T n) := spell (forward s p) (spell (U s) x s.w) s.w
def small (d : Data s) := C s+gain s d.v-3+d.t
def arg (d : Data s) (j : Nat) : T n := selectAt s (stop s j) d.v

theorem oldArg (d : Data s) (j n : Nat) : Old (n := n) (row s) (arg d j) := by
  apply oldAt
  unfold stop
  split <;> exact old_pad _ (old_k _)

theorem apply (d : Data s) (a : j ≤ 1) (e : Added (spell (U s) x s.w ⬝ arg d j) i y)
    (q : C s ≤ i+1) : Added x (d.t+(i+gain s d.v-2+j)) y := by
  have m := low d.toScope
  rw [SingleBlankBase.writes d] at e
  have g := peel (p := stop s j) d.toScope d.v e (by omega)
  exact merge (d.adds _) (finish d.toScope j a (by omega) g)

theorem up (d : Data s) (a : j ≤ 1) (x z : T n) :
    Added x (small d+j+1) (phase s (arg d j) x ⬝ z) := by
  have m := low d.toScope
  have e := leading d.toScope s.w (arg d j) (spell (U s) x s.w) z
  rw [scale d.toScope] at e
  rw [show small d+j+1=d.t+(C s+gain s d.v-2+j) by unfold small;omega]
  exact apply d a e (by omega)

theorem whole (d : Data s) (f : s.w=.D (.L w)) (a : j ≤ 1) (x : T n) :
    Added x (small d+j) (phase s (arg d j) x) := by
  have m := low d.toScope
  have e := leading d.toScope (.L w) (arg d j) (spell (U s) x s.w) (forward s (arg d j))
  have r : C s=cost (.L w) (R s)+1 := by rw [← scale d.toScope,f];rfl
  have u := apply d a e (by omega)
  have v : phase s (arg d j) x=spell (forward s (arg d j)) (spell (U s) x s.w) (.L w) ⬝
      forward s (arg d j) := by rw [phase,f];rfl
  rw [v,show small d+j=d.t+(cost (.L w) (R s)+gain s d.v-2+j) by unfold small;omega]
  exact u

end FrontierResearch.SingleBlankPeel
