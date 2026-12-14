import FrontierResearch.SingleBlankSelect

/-! At a terminal LD the word with coefficient U x needs no trigger. An old delayed exchange controls the number of operands in the first B above the first A. -/
namespace FrontierResearch.SingleBlankDelay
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

open SingleBlankSelect (Select High)

theorem change (v : Conv a p) (w : Word) (x : T n) : Conv (spell a x w) (spell p x w) := by
  induction w with
  | start => exact .ap v (.refl _)
  | L _ ih => exact .ap v ih
  | D _ ih => exact .ap ih v

theorem read (f : ∀ {x y}, Added (p ⬝ x) (l+3) y → Conv y (x ⬝ a))
    (h : Balanced w b) (g : Added (spell p x w) i y)
    (j : i+rights w=lefts w*(l+2)+2) : Added (x ⬝ a) 1 y := by
  induction h generalizing i y with
  | start =>
    rw [lefts,rights,Nat.one_mul] at j
    rw [show i=l+3+1 by omega] at g
    obtain ⟨z,q,t⟩ := SingleOnePass.take g
    exact shift (f q) t
  | @L w b h ih =>
    rw [lefts,rights,Nat.succ_mul] at j
    have t := weight h
    have u := Nat.mul_le_mul_left (lefts w) (show 1 ≤ l+2 by omega)
    have k : l+3≤i := by omega
    rw [show i=l+3+(i-(l+3)) by omega] at g
    obtain ⟨z,q,t⟩ := SingleOnePass.take g
    have r : Added (spell p x w) 1 z := .push (.same (.refl _)) (f q)
    exact ih (merge r t) (by omega)
  | D _ ih =>
    rw [lefts,rights] at j
    exact ih (merge (.push (.same (.refl _)) (.refl _)) g) (by omega)

theorem atD (d : Data s) (u : All s) (h : R s=2) (e : s.w=.D (.L w)) :
    High s (.both .seed) := by
  intro l
  let i := J s*(l+2)+2-D s
  have r : J s=D s+(d.d+1) := weight d.balance
  have k := d.counts.1
  have u1 := Nat.le_mul_of_pos_left l (show 0<J s by omega)
  have k1 : l+4≤i ∧ i+D s=J s*(l+2)+2 := by
    unfold i;rw [Nat.mul_add];exact ⟨by omega,by omega⟩
  refine ⟨i-4,by omega,?_⟩
  intro p o
  obtain ⟨a,j,t⟩ := delay d u (l+3) (old_pad (R s) o)
  refine ⟨_,old_pad (C s) j,fun {x y} g => ?_⟩
  let m := U s ⬝ x
  have q : Conv (spell m (pad (C s) a) s.w) a := by
    have f := trigger (basic d.toScope x) (.L w) (pad (C s) a) m
    have r : cost (.L w) (R s)+1=C s := by rw [← scale d.toScope,e];rfl
    rw [r] at f
    rw [e]
    exact SingleTail.finish f
  have b := SingleBlankLayer.underTwo d.toScope h m (pad (C s) a)
  have v := shift (.ap (.refl m) (change q s.w m)) (before (operands _ _ 2) b)
  have r := SingleBlankTrigger.on (basic d.toScope x) v (by decide)
  have b' := merge r g
  rw [show R s+2+(i-4)=i by omega] at b'
  have p1 := read (p := a) t d.balance b' k1.2
  obtain ⟨z,b⟩ := strip p1
  exact (zero b).trans (tip d.toScope _ _ _)

end FrontierResearch.SingleBlankDelay
