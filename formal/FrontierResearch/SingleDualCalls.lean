import FrontierResearch.SingleDualValue

/-! Four programmed calls and the U-controlled branch of the return. The selectors land at one of two positions differing by two. -/
namespace FrontierResearch.SingleDualCalls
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

open SingleDualJump (expand viaU)
open SingleDualSize (wide)

theorem LL (d : Layout b) : Conv (spell d.L d.L s.w) (pad 2 (U s)) := by
  have m := wide b
  have t : Hit d.l 17 (pad (b.h+P b-18) (U s)) := d.atL _ (by decide)
  refine (spellL _ _).trans (expand (i := 17) (n := b.h+P b-20) b.d d.writesL
    (firstL d) (atL d) (by decide) t ?_ (by omega))
  rw [d.lenL,lengthSL]
  omega

theorem LV (d : Layout b) : Conv (spell d.L (V0 d) s.w) (pad 2 (U s)) := by
  have m := wide b
  have t : Hit d.l 19 (pad (b.h+P b-18) (U s)) := d.atL _ (by decide)
  refine (spellL _ _).trans (viaU (i := 19) (n := b.h+P b-20) b.d d.writesL
    (firstL d) t ?_ (by omega) (by rw [lengthSL];omega))
  rw [d.lenL,lengthSL]
  omega

theorem LY (d : Layout b) (x : T 1) : Conv (d.L ⬝ Y d x) d.A := by
  have m := wide b
  have t : Hit (sy d x) 17 (pad (N b+b.h-20) d.A) := mark d x _ (by decide)
  refine (d.writesL _).trans (expand (i := 17) (m := 0) (n := N b+b.h-20) b.d
    (writesY _ _) (atL d) (atM d x) (by decide) t ?_ rfl)
  rw [d.lenL,lengthY]
  omega

theorem YL (d : Layout b) (x : T 1) : Conv (Y d x ⬝ d.L) (pad 2 (U s)) := by
  have m := wide b
  have t : Hit d.l 27 (pad (N b+b.h-28) (U s)) := d.atL _ (by decide)
  refine (writesY _ _ _).trans (expand (i := 27) (n := N b+b.h-30) b.d
    d.writesL (atM d x) (atL d) (by decide) t ?_ (by omega))
  rw [d.lenL,lengthY]
  omega

theorem VW (d : Layout b) (x : T 1) : Conv (app (V0 d) (W0 d x)) (U s) := by
  have m := wide b
  have t : Hit d.l 29 (pad (b.h+full b-30) (U s)) := d.atL _ (by decide)
  refine viaU (i := 29) (m := 0) (n := b.h+full b-30) b.d d.writesL
    (firstW d x) t ?_ rfl (by rw [lengthW];omega)
  rw [d.lenL,lengthW]
  omega

theorem YY (d : Layout b) (x : T 1) : Conv (Y d x ⬝ Y d x) (pad (edge s b.h-1) k) := by
  have m := wide b
  have t : Hit (sy d x) 27 (pad (2*N b-30) (pad (edge s b.h-1) k)) := mark d x _ (by decide)
  refine (writesY _ _ _).trans (expand (i := 27) (m := 0) (n := 2*N b-30) b.d
    (writesY _ _) (atM d x) (atM d x) (by decide) t ?_ rfl)
  rw [lengthY]
  omega

end FrontierResearch.SingleDualCalls
