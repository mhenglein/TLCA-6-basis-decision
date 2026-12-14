import FrontierResearch.SingleUnitFront

/-! Set the lengths before choosing the two appender prefixes. I, Ypos and Hpos are zero-based indices. -/
namespace FrontierResearch.SingleUnitFrame
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleBlankBase (rank)
open SingleSoleBase (P)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case countP three)
open SingleZeroPrescribe (Fill)
open SingleUnitFront (Front)

def A (s : Spec) := P s+10
def Z (s : Spec) := A s+8
def I (s : Spec) := P s-1-rank s
def Ypos (s : Spec) := A s-1-2*rank s
def Hpos (s : Spec) := A s-1-rank s
def skipR (s : Spec) := A s-P s-rank s-2

structure Frame (s : Spec) where
  c : Case s
  lead : Nat
  front : Front s s.w (lead+1) true
  h : Nat
  hi : Z s+1 ≤ h
  fill : Fill s (Z s+1) h

variable {b : Frame s}

theorem make (c : Case s) : Nonempty (Frame s) := by
  obtain ⟨i,u⟩ := SingleUnitFront.final c
  obtain ⟨h,v,t⟩ := SingleUnitFill.fill c (Z s+1)
  exact ⟨⟨c,i,u,h,v,t⟩⟩

def N (b : Frame s) := J s*b.h+D s+2
def Q (b : Frame s) := J s*N b+D s
def long (b : Frame s) := J s*(Q b+2)+D s+2
def pre (b : Frame s) := (b.lead+1)*Q b
def cost (b : Frame s) := long b-N b-1

theorem bounds (b : Frame s) :
    Z s+1 ≤ N b ∧ N b+2 ≤ Q b ∧ Q b+3 ≤ long b ∧ Q b ≤ pre b := by
  obtain ⟨j,d⟩ := b.c.d.counts
  have h := b.hi
  have m := Nat.le_mul_of_pos_left b.h (show 0<J s by omega)
  have n := Nat.mul_le_mul_right (N b) j
  have u := Nat.le_mul_of_pos_left (Q b+2) (show 0<J s by omega)
  refine ⟨?_,?_,?_,Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
  · unfold N;omega
  · unfold Q
    have g : 1 ≤ N b := by unfold N;omega
    omega
  unfold long;omega

theorem places (c : Case s) :
    I s+2+skipR s=Ypos s ∧ P s-1+2+skipR s=Hpos s ∧
    (I s=0 ∧ P s=3 ∨ 2 ≤ I s) := by
  have b := three c
  have v := countP c
  have h := SingleBlankTrigger.range s
  refine ⟨?_,?_,?_⟩
  · unfold I skipR Ypos A;omega
  · unfold skipR Hpos A;omega
  unfold I
  rcases c.d.ending with ⟨w,e⟩|⟨w,e⟩
  · have l := SingleUnitBase.five c e
    have r : rank s=1 := by rw [rank,e]
    right;omega
  have r : rank s=2 := by rw [rank,e]
  by_cases t : P s=3
  · exact .inl ⟨by omega,t⟩
  right;omega

end FrontierResearch.SingleUnitFrame
