import FrontierResearch.SingleDualShort

/-! At the short state U calls the return directly, K uses the distant selector, and H uses the fixed first entry of its list. -/
namespace FrontierResearch.SingleDualSpecial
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

open SingleDualList (after further)

theorem large (b : Frame s) (e : lastD s.w=true) :
    C s+P b+offset s+4 ≤ len1 b ∧ 80 ≤ len1 b := by
  have q := SingleDualSize.range b
  have u := SingleDualSize.small b
  have v := wide b
  rw [len1,e,if_pos rfl]
  exact ⟨by omega,by omega⟩

theorem fromH (h : Hit l 0 (Y d x)) (v : Ends l (suffix d x z true)) (m : 4≤l.length)
    (p q : T 1) :
    ∃ r : Terms, r.length+2=sizeH s+l.length ∧ Ends r (suffix d x z true) ∧
      Conv (app (H s p q) l) (app p (sy d x++r)) := by
  obtain ⟨t,n,g⟩ := fixed b.d p q
  rw [List.cons_append] at n g
  have j := SingleDualJump.firstHead g h
  refine ⟨(t++[q])++l.drop 1,?_,further _ (after v ?_),?_⟩
  · rw [List.length_cons] at n
    rw [List.length_append,List.length_drop];omega
  · exact m
  rw [List.cons_append] at j
  exact j.trans (SingleList.take (writesY d x p) _)

theorem giveK (d : Layout b) (x z : T 1) (t : Terms) :
    Shift (app k (short d x z t)) (short d x z t) 3 0 (pad (edge s b.h-1) k) := by
  refine ⟨[],rfl,?_⟩
  exact lift ((Conv.ap (k_two _ _) (.refl _)).trans (SingleDualCalls.YY d x))
    (t++(E d x true ++ [z]))

theorem resetS (h : State d x true z) (e : lastD s.w=true) (c : Coef s (fixedP s) y) :
    Conv (G d z ⬝ y) (recvr d ⬝ z) := by
  obtain ⟨t,n,v⟩ := runS h e
  have m := sizeS d x z e n
  have w := wide b
  have u := large b e
  have f : Ends (short d x z t) (suffix d x z true) := further _ (endE _ _ _ _)
  have j : Hit (short d x z t) 0 (Y d x) := ⟨_,rfl⟩
  refine (v y).trans ?_
  rcases c with rfl|rfl|⟨q,rfl⟩
  · have g := atOffset d x z n
    have a := SingleDualShift.act (giveK d x z t) g
      (by rw [show edge s b.h=C s+P b+offset s-3 by rfl];omega) (by omega) (by omega)
    exact land (n := len1 b-C s-P b-offset s-1) f a (by omega) (by omega)
  · have j1 : Hit (short d x z t) 1 (back s true (len1 b)) := ⟨_,rfl⟩
    have j2 : Hit (short d x z t) 2 (Y d x) := ⟨_,rfl⟩
    obtain ⟨r,p,a⟩ := SingleDualControl.fromU b.d j j1 j2
    exact a.trans (returnAt (further r (after f (by change 3+3≤_;omega)))
      (by rw [List.length_append,List.length_drop];omega))
  obtain ⟨r,p,g,a⟩ := fromH j f (by omega) (fixedP s) q
  have j3 := SingleSpot.right r (whereH d x)
  have l : (sy d x++r).length=N b+r.length := by rw [List.length_append,lengthY]
  have i := pick j3 (by omega)
  exact land (n := N b+len1 b-63) (further (sy d x) g) (a.trans i) (by omega) (by omega)

theorem reset (h : State d x i z) (c : Coef s (fixedP s) y) :
    Conv (G d z ⬝ y) (recvr d ⬝ z) := by
  cases e : lastD s.w
  · exact SingleDualOrdinary.resetL h e c
  cases i
  · exact SingleDualOrdinary.resetM h e c
  exact resetS h e c

end FrontierResearch.SingleDualSpecial
