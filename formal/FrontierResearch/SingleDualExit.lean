import FrontierResearch.SingleDualSpecial

/-! Choose the first entry of the exit H to select the stored input. Its successor disappears and the length of the remaining list is exact. -/
namespace FrontierResearch.SingleDualExit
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

open SingleDualHigh (whereH whereK withMain)

open SingleDualShort (prefix3 short runS sizeS atOffset)

open SingleDualSpecial (reset large)
open SingleDualList (finish after further)

def out (b : Frame s) : T 1 := pad (N b-3) k
def lead (b : Frame s) : T 1 := pad (len1 b+sizeH s-3) (U s ⬝ out b)
def gate (b : Frame s) : T 1 := H s (if lastD s.w then out b else lead b) k
def debt (b : Frame s) := if lastD s.w then sizeH s+len1 b-1 else 4

theorem oldGate (b : Frame s) : Good s (gate b) := by
  have v : Good s (out b) := old_pad _ (old_k _)
  apply oldH _ (old_k _)
  split
  · exact v
  exact old_pad _ (old_ap (old_u _) v)

theorem stored (d : Layout b) (x : T 1) (t : Terms) :
    Added x (t.length+1) (app (out b) (sy d x++t)) := by
  have u := wide b
  have a := lengthY d x
  rw [sy,List.length_append] at a
  have h : Hit (sy d x) (N b-3) x :=
    SingleSpot.left _ (SingleSpot.head _ _) (by simp only [List.length_cons,List.length_nil] at a;omega)
  have i : (sy d x++t).length=N b+t.length := by rw [List.length_append,lengthY]
  have e := pick (SingleSpot.right t h) (by omega)
  have n : ((sy d x++t).drop (N b-3+2)).length=t.length+1 := by rw [List.length_drop];omega
  rw [← n]
  exact before (SingleList.count _ _) e

theorem exitL (h : State d x true z) (e : lastD s.w=false) :
    Added x 4 (G d z ⬝ H s (lead b) k) := by
  have u := SingleDualOrdinary.largeL b true e
  change P b+24 ≤ len1 b at u
  have m := wide b
  have i : (long d x z true).length=len1 b := sizeL d x z true e
  have j := SingleDualControl.fromH b.d (prefixL x z true (atL d)) (lead b) k
  obtain ⟨r,n,y⟩ := j
  have w : Ends (long d x z true) (suffix d x z true) := further _ (endE _ _ _ _)
  have g := finish (x := U s ⬝ out b) (i := len1 b+sizeH s-3)
    (further r (after (i := 1) w (by change 1+3≤_;omega))) (by
      rw [List.length_append,List.length_drop];change _+3=_;omega)
  have f := fire b.d (out b) (Y d x) d.L
  let t := [spell (out b) d.L s.w,out b,z]
  exact before (stored d x t) ((runL h e _).trans (y.trans (g.trans
    ((Conv.ap f (.refl z)).trans (SingleList.take (writesY d x _) t)))))

theorem exitD (h : State d x true z) (e : lastD s.w=true) :
    Added x (sizeH s+len1 b-1) (G d z ⬝ H s (out b) k) := by
  obtain ⟨t,n,v⟩ := runS h e
  have m := sizeS d x z e n
  have u := large b e
  have f : Ends (short d x z t) (suffix d x z true) := further _ (endE _ _ _ _)
  have j : Hit (short d x z t) 0 (Y d x) := ⟨_,rfl⟩
  obtain ⟨r,p,_,a⟩ := SingleDualSpecial.fromH j f (by omega) (out b) k
  rw [show sizeH s+len1 b-1=r.length+1 by omega]
  exact before (stored d x r) ((v _).trans a)

theorem exit (h : State d x true z) : Added x (debt b) (G d z ⬝ gate b) := by
  rw [gate,debt]
  cases e : lastD s.w
  · exact exitL h e
  exact exitD h e

theorem costGate (b : Frame s) (x : T 1) : Added x (cost s) (spell (gate b) x s.w) := by
  obtain ⟨t,n,h⟩ := fixed b.d (if lastD s.w then out b else lead b) k
  have v := SingleWordList.read h x s.w
  exact before (by
    have i := SingleList.count x (emit (gate b) ((if lastD s.w then out b else lead b)::t++[k]) s.w)
    rw [sizeE,n] at i
    exact i) v

end FrontierResearch.SingleDualExit
