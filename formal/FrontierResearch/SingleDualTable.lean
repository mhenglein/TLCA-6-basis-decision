import FrontierResearch.SingleDualSize

/-! The control entries. Lean uses zero-based indices throughout the table. -/
namespace FrontierResearch.SingleDualTable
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

def V (s : Spec) (a : T 1) := U s ⬝ a
def R0 (s : Spec) (a : T 1) := W s (V s a) (U s)
def leftC (s : Spec) : T 1 := U s ⬝ pad 19 k
def rightC (s : Spec) : T 1 := U s ⬝ pad 29 k
def second : T 1 := pad 59 k
def fixedP (s : Spec) : T 1 := pad (59+sizeH s) k
def back0 (s : Spec) (i : Nat) : T 1 := pad (i-2) (H s (pad 14 k) k)
def back1 (s : Spec) (i : Nat) : T 1 := pad (i-3) (U s ⬝ pad 11 k)

def left (b : Frame s) (i : Nat) : T 1 :=
  if i=0 then leftC s else
  if i=1 then second else
  if i=15 ∨ i=16 then back0 s (len0 b-P b-21) else
  if i=17 ∨ i=19 then pad (b.h+P b-18) (U s) else
  if i=22 then pad 35 k else
  if i=27 then pad (N b+b.h-28) (U s) else
  if i=29 then pad (b.h+full b-30) (U s) else
  if i=59 then pad (P b-42) k else k

def small (b : Frame s) (a l : T 1) (i : Nat) : T 1 :=
  if i=0 then rightC s else
  if i=1 then second else
  if i=3 then pad (far b-1) k else
  if i=11 then pad (N b-11) (R0 s l) else
  if i=14 then pad (N b+sizeH s-17) (R0 s l) else
  if i=17 then pad (N b+b.h-20) a else
  if i=19 then back1 s (len1 b-P b-21) else
  if i=27 then pad (2*N b-30) (pad (edge s b.h-1) k) else
  if i=29 then pad (N b+Q b-30) (back1 s (len1 b)) else
  if i=32 then pad 25 k else
  if i=49 ∨ i=50 then pad (full b-far b-3) (U s) else
  if i=59 then back0 s (len0 b-61) else
  if i=62 then pad (full b-N b-65) (U s) else k

def right (b : Frame s) (a l : T 1) (i : Nat) : T 1 :=
  if i < 63 then small b a l i else
  if i=59+sizeH s then back1 s (N b+len1 b-63) else
  if i=offset s-1 then back1 s (len1 b-C s-P b-offset s-1) else
  if i=edge s b.h-1 ∨ i=edge s b.h-2 then pad (Q b-N b-edge s b.h-1) (back1 s (len1 b)) else k

def top (b : Frame s) (i : Nat) : T 1 := if i=49 then pad (b.a-51) (U s) else k

theorem old0 (s : Spec) (n : Nat) : Good s (back0 s n) :=
  old_pad _ (oldH (old_pad _ (old_k _)) (old_k _))

theorem old1 (s : Spec) (n : Nat) : Good s (back1 s n) :=
  old_pad _ (old_ap (old_u _) (old_pad _ (old_k _)))

theorem branch {q : Prop} [Decidable q] (o : Good s x) (p : Good s y) :
    Good s (if q then x else y) := by
  split
  · exact o
  · exact p

theorem oldL (b : Frame s) (i : Nat) : Good s (left b i) := by
  unfold left
  apply branch
  · exact old_ap (old_u _) (old_pad _ (old_k _))
  apply branch
  · exact old_pad _ (old_k _)
  apply branch
  · exact old0 _ _
  apply branch
  · exact old_pad _ (old_u _)
  apply branch
  · exact old_pad _ (old_k _)
  apply branch
  · exact old_pad _ (old_u _)
  apply branch
  · exact old_pad _ (old_u _)
  apply branch
  · exact old_pad _ (old_k _)
  exact old_k _

theorem oldS (b : Frame s) (oa : Good s a) (ol : Good s x) (i : Nat) :
    Good s (small b a x i) := by
  have r : Good s (R0 s x) := allowed (old_ap (old_u _) ol) (old_u _)
  unfold small
  apply branch
  · exact old_ap (old_u _) (old_pad _ (old_k _))
  apply branch
  · exact old_pad _ (old_k _)
  apply branch
  · exact old_pad _ (old_k _)
  apply branch
  · exact old_pad _ r
  apply branch
  · exact old_pad _ r
  apply branch
  · exact old_pad _ oa
  apply branch
  · exact old1 _ _
  apply branch
  · exact old_pad _ (old_pad _ (old_k _))
  apply branch
  · exact old_pad _ (old1 _ _)
  apply branch
  · exact old_pad _ (old_k _)
  apply branch
  · exact old_pad _ (old_u _)
  apply branch
  · exact old0 _ _
  apply branch
  · exact old_pad _ (old_u _)
  exact old_k _

theorem oldR (b : Frame s) (oa : Good s a) (ol : Good s x) (i : Nat) :
    Good s (right b a x i) := by
  unfold right
  apply branch
  · exact oldS _ oa ol _
  apply branch
  · exact old1 _ _
  apply branch
  · exact old1 _ _
  apply branch
  · exact old_pad _ (old1 _ _)
  exact old_k _

theorem oldA (b : Frame s) (i : Nat) : Good s (top b i) := by
  unfold top
  apply branch
  · exact old_pad _ (old_u _)
  · exact old_k _

end FrontierResearch.SingleDualTable
