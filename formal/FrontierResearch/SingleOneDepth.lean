import FrontierResearch.SingleOneGain

/-! A single probe supplies every closed projection, once the mixed sequence yields consecutive upwards shifts. -/
namespace FrontierResearch.SingleOneDepth
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleOneLoad (C)
open SingleOneGain (Data small gains)
open SingleWordShift (Reach grow high down)
open SinglePump (Deep)
open SingleBalance (Balanced)

theorem seed (h : s.m = 1) (n : Nat) : Reach s n (C s+1+M s+s.r) := by
  let a := U s (n := n+1) ⬝ k
  have o : Old (row s) a := old_ap (old_u _) (old_k _)
  refine ⟨_,allowed o o,fun x => ?_⟩
  obtain ⟨y,r⟩ := strip (show Added _ (s.r+1) _ from give s a a x)
  have e := SingleOneLoad.first h k (spell a x s.w) y
  exact merge (merge (SingleOneLoad.full h s.w k x k) e) r

def step (v : Data s) := small v+R s+s.r

theorem up (v : Data s) (j : Nat) (e : j ≤ 1) :
    ∀ i, Reach s n i → Reach s n (i+(step v+1+j)) := by
  obtain ⟨p,w,g⟩ := gains v j e n
  rintro i ⟨a,o,f⟩
  refine ⟨grow s p a,allowed (old_u _) (allowed (old_ap (old_u _) w) o),fun x => ?_⟩
  let y := spell (U s) x s.w
  have t := merge (f _) (merge (give s (U s ⬝ p) a y) (give s (U s) (W s (U s ⬝ p) a) x))
  rw [show i+(R s+R s)=i+R s+s.r+1 by unfold R;omega] at t
  obtain ⟨z,r⟩ := strip t
  rw [show i+(step v+1+j) = small v+j+1+(i+R s+s.r) by unfold step;omega]
  exact merge (g.1 x z) r

theorem consecutive {P : Nat → Prop} (p : Nat)
    (h : ∀ n, P n → P (n+(p+1))) (e : ∀ n, P n → P (n+(p+2)))
    (k : ∃ j, ∀ n, P (n+(j+1)) → P n) (u : P b) (i : Nat) : P i := by
  obtain ⟨_,d⟩ := k
  have f := (SingleShift.both h d).1
  have q := (SingleShift.both e d).1
  have r : SingleShift.Period P 1 := by
    intro i
    have x := f (i+1)
    rw [show i+1+(p+1) = i+(p+2) by omega] at x
    exact x.symm.trans (q i)
  have z (m : Nat) : P m ↔ P 0 := by
    induction m with
    | zero => exact Iff.rfl
    | succ m ih => exact (r m).trans ih
  exact (z i).mpr ((z b).mp u)

theorem depths (g : Balanced s.w d) (u : Deep (row s)) (e : ∀ i, Reach s 0 i)
    (b : Nat) : Represents (LastBlock.basis (row s)) (SingleDepth.target b) := by
  obtain ⟨a,o,i,t⟩ := high g u 0 b
  obtain ⟨p,v,r⟩ := e i
  apply SinglePump.represent (ready o v)
  intro x
  have z := merge (r (pad (R s+b+i) x)) (SingleTail.shift (Conv.ap (.refl _) (t x)) (give s a p x))
  rw [show R s+b+i = i+R s+b by omega] at z
  exact remove _ _ z

theorem all (v : Data s) (u : Deep (row s)) : SingleWordChain.All s := by
  have e := consecutive (step v) (up v 0 (by decide)) (up v 1 (by decide))
    (down v.balance u 0) (seed v.one 0)
  exact fun t => SingleDepth.supply (depths v.balance u e t) 2

end FrontierResearch.SingleOneDepth
