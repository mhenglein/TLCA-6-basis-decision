import FrontierResearch.SingleSoleBase

/-! A call and its two-input variants, with exactly one literal trailing copy. -/
namespace FrontierResearch.SingleSoleFire
open T SingleWire SingleLength SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (rank)
open SingleBlankTrigger (Acts cost)
variable {s : Spec} {w : Word} {a x y z f p : T n}
open SingleSoleBase (Data P groups budget)
open SingleBlankChoice (fixed forward)

theorem one (c : Data s) : R s=1 := by rw [R,c.r]

theorem enough (c : Data s) : groups c.v+3 ≤ P s := by
  have j : J s=D s+(c.d+1) := weight c.balance
  have := c.counts.2
  have := budget c
  unfold P;omega

theorem fire (c : Data s) (a y z : T n) :
    Conv (U s ⬝ a ⬝ y ⬝ z) (y ⬝ spell a z s.w ⬝ a) := by
  have h := act s a y z
  rw [c.m,one c] at h
  exact h

theorem basic (c : Data s) (a : T n) : Acts (U s ⬝ a) 1 :=
  fun _ _ => .push (.push (.same (.refl _)) (.refl _)) (fire c _ _ _)

theorem single (c : Data s) (p x : T n) : Added p (rank s) (spell p x s.w) := by
  rcases c.ending with ⟨w,e⟩|⟨w,e⟩
  · rw [rank,e]
    exact .push (.same (.refl _)) (.refl _)
  rw [rank,e]
  exact .push (.push (.same (.refl _)) (.refl _)) (.refl _)

theorem fix (c : Data s) (p x : T n) : Conv (spell (fixed s p) x s.w) p :=
  SingleTail.finish (single c _ _)

theorem pass (c : Data s) (p x z : T n) :
    Conv (forward s p ⬝ x ⬝ z) (x ⬝ p ⬝ fixed s p) :=
  (fire c _ _ _).trans (.ap (.ap (.refl _) (fix c _ _)) (.refl _))

theorem first (c : Data s) (p x z : T n) (w : Word) :
    Added (x ⬝ p) (lefts w+rights w) (spell (forward s p) x w ⬝ z) := by
  induction w generalizing z with
  | start => exact .push (.same (.refl _)) (pass c _ _ _)
  | L w ih =>
    rw [lefts,rights,Nat.add_right_comm]
    exact .push (ih _) (fire c _ _ _)
  | D w ih => exact .push (ih _) (.refl _)

theorem seed (c : Data s) :
    Increases (U s ⬝ (U s ⬝ k) ⬝ (U s ⬝ k) : T n) (P s+2) := by
  intro x
  have h := (fire c (U s ⬝ k) (U s ⬝ k) x).trans (fire c _ _ _)
  have i := SingleBlankTrigger.trigger (basic c k) s.w x (spell k (U s ⬝ k) s.w)
  rw [cost,Nat.mul_one] at i
  exact .push i h

end FrontierResearch.SingleSoleFire
