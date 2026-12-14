import FrontierResearch.SingleDualControl

/-! For terminal L both state lists begin in the first program. For terminal D the list of state zero begins in the second program. -/
namespace FrontierResearch.SingleDualLong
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

def long (d : Layout b) (x z : T 1) (i : Bool) :=
  emit z (E d x i) s.w ++ (E d x i ++ [z])
def middle (d : Layout b) (x z : T 1) :=
  emit z (extra d x) s.w ++ (E d x false ++ [z])

theorem runL (h : State d x i z) (v : lastD s.w=false) (y : T 1) :
    Conv (G d z ⬝ y) (app y (long d x z i)) := by
  have u := h
  rw [State,v] at h
  exact (asList u y).trans (SingleList.take (SingleWordList.read h y s.w) _)

theorem runM (h : State d x false z) (v : lastD s.w=true) (y : T 1) :
    Conv (G d z ⬝ y) (app y (middle d x z)) := by
  have u := h
  rw [State,v] at h
  exact (asList u y).trans (SingleList.take (SingleWordList.read h y s.w) _)

theorem length0 (d : Layout b) (x : T 1) : (E d x false).length=P b+3 := by
  rw [E,List.length_append,lengthSL];rfl

theorem length1 (d : Layout b) (x : T 1) : (E d x true).length=P b+full b+2 := by
  rw [E,List.length_append,List.length_append,lengthSL,lengthW,Nat.add_assoc];rfl

theorem sizeL (d : Layout b) (x z : T 1) (i : Bool) (v : lastD s.w=false) :
    (long d x z i).length=width b i := by
  rw [long,List.length_append,List.length_append,sizeE]
  cases i
  · change J s * _ + D s + _=len0 b
    rw [len0,v,length0,if_neg (by decide),Nat.succ_mul,List.length_singleton];omega
  change J s * _ + D s + _=len1 b
  rw [len1,v,length1,if_neg (by decide),Nat.succ_mul,List.length_singleton];omega

theorem sizeM (d : Layout b) (x z : T 1) (v : lastD s.w=true) :
    (middle d x z).length=len0 b := by
  rw [middle,List.length_append,List.length_append,sizeE,extra,List.length_append,
    length0,lengthW,len0,v,if_pos rfl,List.length_singleton,List.length_singleton,J,D];omega

theorem prefixL (x z : T 1) (i : Bool) (h : Hit d.l j a) : Hit (long d x z i) j a := by
  have u := early d.L s.w h
  apply SingleSpot.right
  apply early
  cases i <;> exact SingleSpot.right _ u

theorem prefixM (z : T 1) (h : Hit (sy d x) j a) : Hit (middle d x z) j a :=
  SingleSpot.right _ (early _ _ (SingleSpot.right _ (SingleSpot.right _ (early _ _ h))))

theorem chosen (d : Layout b) (x z : T 1) (i : Bool) :
    Hit (long d x z i) (P b+19) (back s i (width b i-P b-21)) := by
  apply SingleSpot.right
  cases i
  · obtain ⟨t,h⟩ := SingleRackConfig.twoLists b.d.b (counts b.d).1 z (E d x false)
    have a (j : Nat) (m : j=15 ∨ j=16) :
        Hit (E d x false) j (back0 s (len0 b-P b-21)) := by
      apply SingleSpot.right
      apply early
      rcases m with rfl|rfl <;> exact d.atL _ (by decide)
    rcases h with h|h
    · rw [h]
      exact SingleSpot.right _ (SingleSpot.left _ (a 16 (.inr rfl)) (by rw [length0]))
    rw [h]
    exact SingleSpot.right _ (SingleSpot.left _ (a 15 (.inl rfl)) (by
      rw [List.length_append,length0,List.length_singleton]))
  have g : Hit (sy d x) 19 (back1 s (len1 b-P b-21)) := mark d x _ (by decide)
  apply early
  rw [E]
  exact SingleSpot.left _ (SingleSpot.right _ (SingleSpot.right _ (early _ _ g))) (by rw [lengthSL])

end FrontierResearch.SingleDualLong
