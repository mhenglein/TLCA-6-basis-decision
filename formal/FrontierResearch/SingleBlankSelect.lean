import FrontierResearch.SingleBlankDepth

/-! Pass the bottom of a layer sequence to a prescribed receiver. Noninitial L layers can accept arbitrarily many spare operands before the next selection. -/
namespace FrontierResearch.SingleBlankSelect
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

open SingleBlankPeel (phase small arg oldArg)
open SingleWordChain (Known All Delay)
open SinglePump (Deep)

open SingleOnePass (take)
open SingleBlankDepth (delay)

def Select (s : Spec) (v : Layers) (i : Nat) :=
  ∀ {p}, Known s p → ∃ a, Known s a ∧ ∀ {x y},
    Added (eval s x v ⬝ a) i y → Conv y (p ⬝ x)

def High (s : Spec) (v : Layers) := ∀ b, ∃ n, b ≤ n ∧ Select s v n

theorem base (c : Scope s) : Select s .seed 1 := by
  intro p o
  refine ⟨_,old_pad (R s) o,fun {x y} h => ?_⟩
  obtain ⟨z,u⟩ := strip h
  exact (zero u).trans (tip c _ _ z)

theorem pass (d : Data s) (u : All s) (g : Select s v i) (n : Nat)
    {p : T 3} (o : Known s p) :
    ∃ a, Known s a ∧ ∀ {x y}, Added (a ⬝ eval s x v) (n+i) y → Conv y (p ⬝ x) := by
  obtain ⟨b,k,t⟩ := g o
  obtain ⟨f,r,h⟩ := delay d u n k
  refine ⟨f,r,fun m => ?_⟩
  obtain ⟨z,j,e⟩ := SingleOnePass.take m
  exact t (shift (h j) e)

theorem one (d : Data s) (u : All s) (g : Select s v i) : High s (.one v) := by
  intro j
  let n := j+i+1
  have b : i+1 ≤ n := by unfold n;omega
  refine ⟨n,by unfold n;omega,?_⟩
  intro p o
  obtain ⟨a,k,t⟩ := pass d u g (n-i-1) o
  refine ⟨_,old_pad (R s) k,fun {x y} e => ?_⟩
  rw [show n=n-i-1+i+1 by omega] at e
  obtain ⟨z,j⟩ := strip e
  exact t (shift (tip d.toScope _ _ z) j)

theorem wide (d : Data s) (u : All s) (g : Select s v i) (m : 3 ≤ R s) :
    High s (.both v) := by
  intro j
  let n := j+i
  have b : i ≤ n := by unfold n;omega
  refine ⟨n,by unfold n;omega,?_⟩
  intro p o
  obtain ⟨a,k,t⟩ := pass d u g (n-i) o
  refine ⟨_,old_pad (width s (inc s v)-1) k,fun {x y} e => ?_⟩
  obtain ⟨z,h,j⟩ := SingleBlankLayer.last d.toScope (acts d.toScope v x) m
    (pad (width s (inc s v)-1) a)
  rw [show n=n-i+i by omega] at e
  exact t (shift (j.trans (.ap (SingleTail.finish h) (.refl _))) e)

theorem two (c : Scope s) (m : R s=2) (g : High s v) : High s (.both v) := by
  intro j
  obtain ⟨n,b,g⟩ := g (2+j)
  refine ⟨n-2,by omega,?_⟩
  intro p o
  obtain ⟨a,k,t⟩ := g o
  refine ⟨_,old_pad (cost s.w (inc s v)+rank s) k,fun {x y} e => ?_⟩
  rw [show n=2+(n-2) by omega] at t
  exact t (merge (SingleBlankChoice.atTwo c (acts c v x) m a) e)

end FrontierResearch.SingleBlankSelect
