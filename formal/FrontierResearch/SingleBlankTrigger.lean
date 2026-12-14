import FrontierResearch.SingleBlankBase

/-! A partial U consumes a trigger. Its increment describes the net number of new arguments, independently of the trigger. -/
namespace FrontierResearch.SingleBlankTrigger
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

def Acts (a : T n) (q : Nat) := ∀ y z, Added y (q+1) (a ⬝ y ⬝ z)
def cost (w : Word) (q : Nat) := lefts w*q+rights w

theorem fire (c : Scope s) (p x z : T n) :
    Conv (U s ⬝ p ⬝ x ⬝ z) (list (x ⬝ spell p z s.w) p (R s)) := by
  have h := act s p x z
  rw [c.m] at h
  exact h

theorem basic (c : Scope s) (p : T n) : Acts (U s ⬝ p) (R s) := by
  intro y z
  rw [Nat.add_comm]
  exact before (more (.push (.same (.refl _)) (.refl _)) _ _) (fire c p y z)

theorem on (v : Acts a q) (h : Added (a ⬝ x) i y) (g : 1 ≤ i) : Added x (q+i) y := by
  cases i with
  | zero => contradiction
  | succ j =>
    obtain ⟨z,e⟩ := strip h
    rw [show q+(j+1)=q+1+j by omega]
    exact merge (v x z) e

theorem trigger (v : Acts a q) (w : Word) (x z : T n) :
    Added x (cost w q+1) (spell a x w ⬝ z) := by
  induction w generalizing z with
  | start => rw [cost,lefts,rights,Nat.one_mul];exact v x z
  | L w ih =>
    rw [cost,lefts,rights,Nat.succ_mul,
      show lefts w*q+q+rights w+1=cost w q+(q+1) by unfold cost;omega]
    obtain ⟨b,e⟩ := strip (v (spell a x w) z)
    rw [show cost w q+(q+1)=cost w q+1+q by omega]
    exact merge (ih b) e
  | D w ih => exact .push (ih a) (.refl _)

theorem send (v : Acts a q) (h : Added (spell a x w) i y) (g : 1 ≤ i) :
    Added x (cost w q+i) y := by
  cases i with
  | zero => contradiction
  | succ j =>
    obtain ⟨z,e⟩ := strip h
    rw [show cost w q+(j+1)=cost w q+1+j by omega]
    exact merge (trigger v w x z) e

theorem single (c : Scope s) (p x : T n) : Added p (rank s) (spell p x s.w) := by
  rcases c.ending with ⟨w,e⟩|⟨w,e⟩
  · rw [rank,e]
    exact .push (.same (.refl _)) (.refl _)
  rw [rank,e]
  exact .push (.push (.same (.refl _)) (.refl _)) (.refl _)

theorem range (s : Spec) : 1 ≤ rank s ∧ rank s ≤ 2 := by
  rw [rank];cases s.w <;> simp

theorem scale (c : Scope s) : cost s.w (R s)=C s := (count c).symm

theorem padded (c : Scope s) (p x : T n) : Conv (spell (pad (rank s) p) x s.w) p :=
  SingleTail.finish (single c _ _)

theorem tailL (c : Scope s) (w : Word) (p x y : T n) :
    ∃ t, Added x (cost (.L w) (R s)) t ∧ Conv (spell (U s ⬝ p) x (.L w) ⬝ y) (t ⬝ p) := by
  let v := spell p y s.w
  have i := more (trigger (basic c p) w x v) p s.r
  rw [show cost w (R s)+1+s.r=cost (.L w) (R s) by
    unfold cost;rw [lefts,rights,Nat.succ_mul];unfold R;omega] at i
  exact ⟨_,i,fire c p _ y⟩

theorem tailD (c : Scope s) (h : s.w=.D (.L w)) (p x : T n) :
    ∃ t, Added x (C s-1) t ∧ Conv (spell (U s ⬝ p) x s.w) (t ⬝ p) := by
  rw [← scale c,h,show cost (.D (.L w)) (R s)=cost (.L w) (R s)+1 from rfl]
  exact tailL c w p x _

end FrontierResearch.SingleBlankTrigger
