import FrontierResearch.SingleDualBuild
import FrontierResearch.SingleDualJump
import FrontierResearch.SingleDualOperations

/-! The fixed list of Y contains the input and starts with the second program. Keep two expansions of lists in word order. -/
namespace FrontierResearch.SingleDualValue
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

def Y (d : Layout b) (x : T 1) := W s d.M0 (U s ⬝ x)
def V0 (d : Layout b) := SingleDualTable.V s d.L
def recvr (d : Layout b) := R0 s d.L
def sy (d : Layout b) (x : T 1) :=
  emit d.M0 d.m s.w ++ [x,spell x d.M0 s.w,x]
def SL (d : Layout b) := emit d.L d.l s.w
def SY (d : Layout b) (x : T 1) := emit (Y d x) (sy d x) s.w
def W0 (d : Layout b) (x : T 1) := SY d x ++ d.a

theorem writesY (d : Layout b) (x : T 1) : Writes (Y d x) (sy d x) := by
  intro y
  have h := (SingleDualBase.run b.d d.M0 (U s ⬝ x) y).trans (fire b.d _ _ _)
  exact h.trans (SingleList.take (SingleWordList.read d.writesM y _) [x,spell x d.M0 s.w,x])

theorem lengthY (d : Layout b) (x : T 1) : (sy d x).length=N b := by
  rw [sy,List.length_append,sizeE,d.lenM,N,J,D];rfl

theorem lengthSL (d : Layout b) : (SL d).length=P b := by
  rw [SL,sizeE,d.lenL];rfl

theorem lengthSY (d : Layout b) (x : T 1) : (SY d x).length=Q b := by
  rw [SY,sizeE,lengthY];rfl

theorem lengthW (d : Layout b) (x : T 1) : (W0 d x).length=full b := by
  rw [W0,List.length_append,lengthSY,d.lenA];rfl

theorem early (a : T 1) (w : Word) (h : Hit l i x) : Hit (emit a l w) i x := by
  obtain ⟨r,g⟩ := SingleWordList.firstE a l w
  rw [g]
  exact SingleSpot.right _ h

theorem hitY (x : T 1) {u : T 1} (h : Hit d.m i u) : Hit (sy d x) i u :=
  SingleSpot.right _ (early _ _ h)

theorem mark (d : Layout b) (x : T 1) (i : Nat) (h : i < 63) :
    Hit (sy d x) i (SingleDualTable.small b d.A d.L i) := by
  have k := SingleDualSize.range b
  have t := d.atM i (by unfold SingleDualSize.last at k;omega)
  rw [right,if_pos h] at t
  exact hitY _ t

theorem atM (d : Layout b) (x : T 1) : Hit (sy d x) 0 (rightC s) :=
  mark d x 0 (by decide)

theorem atL (d : Layout b) : Hit d.l 0 (leftC s) := d.atL _ (by decide)

theorem firstL (d : Layout b) : Hit (SL d) 0 (leftC s) := early _ _ (atL d)
theorem firstY (d : Layout b) (x : T 1) : Hit (SY d x) 0 (rightC s) := early _ _ (atM d x)
theorem firstW (d : Layout b) (x : T 1) : Hit (W0 d x) 0 (rightC s) :=
  SingleSpot.right _ (firstY d x)

theorem spellL (d : Layout b) (x : T 1) :
    Conv (spell d.L x s.w) (app x (SL d)) := SingleWordList.read d.writesL _ _

theorem spellY (d : Layout b) (x y : T 1) :
    Conv (spell (Y d x) y s.w) (app y (SY d x)) := SingleWordList.read (writesY d x) _ _

end FrontierResearch.SingleDualValue
