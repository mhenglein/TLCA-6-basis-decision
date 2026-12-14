import FrontierResearch.SingleDualBase

/-! Lengths of the three programmed lists and of the state arguments. -/
namespace FrontierResearch.SingleDualSize
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleDualBase
open SingleWordList (H oldH runW)
open SingleLength (Added merge before)
open SingleSeries (old_pad)
open SingleSpot (Hit Last)
variable {w : Word} {a0 : Option Word}

def offset (s : Spec) := sizeH s+70
def edge (s : Spec) (h : Nat) := C s+(J s*h+D s)+offset s-3

structure Frame (s : Spec) where
  d : Case s
  h : Nat
  a : Nat
  r : Nat
  longL : 70 ≤ h
  longA : 55 ≤ a
  longR : edge s h+3 ≤ r

def P (b : Frame s) := J s*b.h+D s
def N (b : Frame s) := J s*b.r+D s+3
def Q (b : Frame s) := J s*N b+D s
def full (b : Frame s) := Q b + b.a
def last (b : Frame s) := edge s b.h
def far (b : Frame s) := Q b-N b+48

def len0 (b : Frame s) :=
  if lastD s.w then J s*(full b+1)+D s+P b+4
  else (J s+1)*(P b+3)+D s+1

def len1 (b : Frame s) :=
  if lastD s.w then C s+P b+full b+3
  else (J s+1)*(P b+full b+2)+D s+1

theorem small (b : Frame s) : 2*b.h+1 ≤ P b ∧ 2*b.r+4 ≤ N b ∧ 2*N b+1 ≤ Q b := by
  obtain ⟨j,d⟩ := counts b.d
  have := Nat.mul_le_mul_right b.h j
  have := Nat.mul_le_mul_right b.r j
  have := Nat.mul_le_mul_right (N b) j
  unfold Q P N at *
  exact ⟨by omega,by omega,by omega⟩

theorem range (b : Frame s) : 78 ≤ offset s ∧ offset s+2 ≤ last b ∧ last b+3 ≤ b.r := by
  obtain ⟨h,c,_⟩ := low b.d
  have m := b.longL
  have j := (small b).1
  have i : last b = C s+P b+offset s-3 := rfl
  unfold offset at *
  exact ⟨by omega,by omega,b.longR⟩

theorem wide (b : Frame s) : 141 ≤ P b ∧ 170 ≤ N b ∧ 2*N b+56 ≤ full b := by
  obtain ⟨p,n,q⟩ := small b
  obtain ⟨r,z,h⟩ := range b
  have := b.longL
  have := b.longA
  unfold full
  exact ⟨by omega,by omega,by omega⟩

end FrontierResearch.SingleDualSize
