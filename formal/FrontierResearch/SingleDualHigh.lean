import FrontierResearch.SingleDualOrdinary

/-! The return for the short state begins in the word action of U Y. Either initial trigger gives the same second slot. -/
namespace FrontierResearch.SingleDualHigh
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

open SingleDualSize (last range small)
open SingleDualJump (viaU)

theorem high (d : Layout b) (x : T 1) (i : Nat) (h : i < edge s b.h+3) :
    Hit (sy d x) i (right b d.A d.L i) := hitY x (d.atM i h)

theorem whereH (d : Layout b) (x : T 1) :
    Hit (sy d x) (59+sizeH s) (back1 s (N b+len1 b-63)) := by
  have u := low b.d
  have q := range b
  unfold last offset at q
  have h := high d x (59+sizeH s) (by omega)
  rw [right,if_neg (by omega),if_pos rfl] at h
  exact h

theorem whereK (d : Layout b) (x : T 1) :
    Hit (sy d x) (offset s-1) (back1 s (len1 b-C s-P b-offset s-1)) := by
  have q := range b
  unfold last at q
  have h := high d x (offset s-1) (by omega)
  rw [right,if_neg (by omega),if_neg (by unfold offset;omega),if_pos rfl] at h
  exact h

theorem whereY (d : Layout b) (x : T 1) (i : Nat)
    (e : i=edge s b.h-1 ∨ i=edge s b.h-2) :
    Hit (sy d x) i (pad (Q b-N b-edge s b.h-1) (back1 s (len1 b))) := by
  have q := range b
  unfold last at q
  have h := high d x i (by omega)
  rw [right,if_neg (by omega),if_neg (by unfold offset at q;omega),if_neg (by omega),if_pos e] at h
  exact h

theorem self (d : Layout b) (x : T 1) :
    Conv (spell (Y d x) (Y d x) s.w) (back1 s (len1 b)) := by
  have m := small b
  have q := range b
  unfold last at q
  have c := lengthSY d x
  have e : Hit (SY d x) (N b+(edge s b.h-1))
      (pad (Q b-N b-edge s b.h-1) (back1 s (len1 b))) := by
    obtain ⟨t,h⟩ := SingleRackConfig.twoLists b.d.b (counts b.d).1 (Y d x) (sy d x)
    unfold SY
    rcases h with h|h
    · rw [h]
      exact SingleSpot.right _ (SingleSpot.left _ (whereY d x _ (.inl rfl)) (by rw [lengthY]))
    rw [h]
    exact SingleSpot.right _ (SingleSpot.left _ (whereY d x _ (.inr rfl)) (by
      rw [List.length_append,lengthY,List.length_singleton];omega))
  obtain ⟨t,h⟩ := SingleWordList.firstE (Y d x) (sy d x) s.w
  change SY d x=sy d x++t at h
  rw [h,List.length_append,lengthY] at c
  rw [h] at e
  have a := SingleSpot.cut e (d := (sy d x).length) (m := edge s b.h-1) (by rw [lengthY])
  rw [List.drop_left] at a
  refine (spellY d x _).trans ?_
  rw [h,append]
  have w := (writesY d x (Y d x)).symm.trans (SingleDualCalls.YY d x)
  exact (lift w t).trans (SingleDualList.useK a (by omega))

theorem withMain (d : Layout b) (x : T 1) :
    Conv (spell (Y d x) (Main d x) s.w) (back1 s (len1 b)) := by
  have u := wide b
  have i := small b
  have h : Hit (sy d x) 29 (pad (N b+Q b-30) (back1 s (len1 b))) := mark d x _ (by decide)
  refine (spellY d x _).trans (viaU (i := 29) (m := 0) (n := N b+Q b-30) b.d
    (writesY d x) (firstY d x) h ?_ rfl (by rw [lengthSY];omega))
  rw [lengthY,lengthSY];omega

end FrontierResearch.SingleDualHigh
