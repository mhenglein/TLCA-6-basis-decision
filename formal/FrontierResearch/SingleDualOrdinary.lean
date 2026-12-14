import FrontierResearch.SingleDualLong

/-! Reset both states for a final L and state zero for a final D. -/
namespace FrontierResearch.SingleDualOrdinary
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

open SingleDualSize (Frame P N Q full offset edge far len0 len1)
variable {b : Frame s}

open SingleDualBuild (Layout)
open SingleDualTable (left right top leftC rightC second back0 back1 fixedP R0 V)
variable {d : Layout b}

open SingleDualValue
open SingleDualList (pick Ends)

open SingleDualPair (Atom Main extra longer pair)
variable {i : Bool}

open SingleDualState (headAt E State G start)

open SingleDualReturn (suffix width back endE returnAt land)
open SingleDualFlow (Coef)
open SingleDualShift (Shift act)
open SingleDualSize (wide)

open SingleDualControl (Pattern reach)
open SingleDualState (asList)

open SingleDualLong (long middle runL runM sizeL sizeM length0 length1 prefixL prefixM chosen)

theorem largeL (b : Frame s) (i : Bool) (e : lastD s.w=false) :
    P b+24 ≤ width b i := by
  have m := wide b
  have j := (counts b.d).1
  cases i
  · change _ ≤ len0 b
    have t := Nat.mul_le_mul_right (P b+3) j
    rw [len0,e,if_neg (by decide),Nat.succ_mul];omega
  change _ ≤ len1 b
  rw [len1,e,if_neg (by decide),Nat.succ_mul];omega

theorem largeM (b : Frame s) (e : lastD s.w=true) : 64 ≤ len0 b := by
  have q := wide b
  rw [len0,e,if_pos rfl];omega

theorem resetL (h : State d x i z) (e : lastD s.w=false) (c : Coef s (fixedP s) y) :
    Conv (G d z ⬝ y) (recvr d ⬝ z) := by
  have u := largeL b i e
  have m := wide b
  have j := sizeL d x z i e
  have a : Pattern s (long d x z i) 19 :=
    ⟨prefixL x z i (atL d),prefixL x z i (d.atL _ (by decide)),
      prefixL x z i (d.atL _ (by decide)),prefixL x z i (d.atL _ (by decide)),by decide⟩
  have t : Hit (long d x z i) 59 (pad (P b-42) k) := prefixL x z i (d.atL _ (by decide))
  have q := reach b.d a c t (by omega)
  have p := pick (SingleSpot.cut (chosen d x z i) (d := 61) (m := P b-42) (by omega))
    (by rw [List.length_drop];omega)
  rw [List.drop_drop,show 61+(P b-42+2)=P b+21 by omega] at p
  exact land (l := long d x z i) (SingleDualList.further _ (endE d x z i)) ((runL h e y).trans (q.trans p))
    (by omega) (by omega)

theorem resetM (h : State d x false z) (e : lastD s.w=true) (c : Coef s (fixedP s) y) :
    Conv (G d z ⬝ y) (recvr d ⬝ z) := by
  have u := largeM b e
  have j := sizeM d x z e
  have a : Pattern s (middle d x z) 29 :=
    ⟨prefixM z (atM d x),prefixM z (mark d x _ (by decide)),
      prefixM z (mark d x _ (by decide)),prefixM z (mark d x _ (by decide)),by decide⟩
  have t : Hit (middle d x z) 59 (back s false (len0 b-61)) := prefixM z (mark d x _ (by decide))
  have q := reach b.d a c t (by omega)
  exact land (l := middle d x z) (SingleDualList.further _ (endE d x z false)) ((runM h e y).trans q)
    (by omega) (by omega)

end FrontierResearch.SingleDualOrdinary
