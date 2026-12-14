import FrontierResearch.SingleDualHigh

/-! At a final D the second state needs no input to supply the first three entries. Its actual operator remains the last argument. -/
namespace FrontierResearch.SingleDualShort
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

def prefix3 (d : Layout b) (x : T 1) := [Y d x,back1 s (len1 b),Y d x]

theorem under (v : Conv a p) (y : T 1) (w : Word) :
    Conv (spell a y w) (spell p y w) := by
  induction w with
  | start => exact .ap v (.refl _)
  | L _ ih => exact .ap v ih
  | D _ ih => exact .ap ih v

theorem stock (w : Word) (h : a=Y d x ∨ a=Main d x) :
    ∃ t : Terms, t.length+2=load s w ∧ ∀ y,
      Conv (spell (Main d x) y w ⬝ a) (app y (prefix3 d x ++ t)) := by
  induction w generalizing a with
  | start =>
    have v : Conv (spell (Y d x) a s.w) (back1 s (len1 b)) := by
      rcases h with rfl|rfl
      · exact SingleDualHigh.self d x
      exact withMain d x
    refine ⟨[],?_,fun y => ?_⟩
    · rw [load,lefts,rights,M2 b.d];rfl
    exact (fire b.d _ _ _).trans (.ap (.ap (.refl _) v) (.refl _))
  | L w ih =>
    obtain ⟨t,u,q⟩ := ih (.inl rfl)
    refine ⟨t++[spell (Y d x) a s.w,Y d x],?_,fun y => ?_⟩
    · rw [SingleDualAtoms.addL b.d,List.length_append,← u];rfl
    rw [← List.append_assoc]
    exact (fire b.d _ _ _).trans (SingleList.take (q y) [spell (Y d x) a s.w,Y d x])
  | D w ih =>
    obtain ⟨t,u,q⟩ := ih (.inr rfl)
    refine ⟨t++[a],?_,fun y => ?_⟩
    · rw [List.length_append,List.length_singleton]
      change _=load s w+1
      rw [← u]
    rw [← List.append_assoc]
    exact SingleList.take (q y) [a]

def short (d : Layout b) (x z : T 1) (t : Terms) :=
  (prefix3 d x ++ t) ++ (E d x true ++ [z])

theorem runS (h : State d x true z) (e : lastD s.w=true) :
    ∃ t : Terms, t.length+3=C s ∧ ∀ y, Conv (G d z ⬝ y) (app y (short d x z t)) := by
  obtain ⟨w,u⟩ := endsD b.d e
  have v : Conv z (Main d x) := by rw [State,e] at h;exact h
  obtain ⟨t,n,q⟩ := stock (.L w) (d := d) (x := x) (.inr rfl)
  refine ⟨t,?_,fun y => ?_⟩
  · rw [C,u]
    change t.length+2+1=load s (.L w)+1
    rw [n]
  have p : Conv (spell z y s.w) (app y (prefix3 d x ++ t)) := by
    rw [u]
    exact (under v y _).trans (q y)
  exact (asList h y).trans (SingleList.take p _)

theorem sizeS (d : Layout b) (x z : T 1) (e : lastD s.w=true) (n : t.length+3=C s) :
    (short d x z t).length=len1 b := by
  simp only [short,prefix3,List.length_append,List.length_cons,List.length_nil,
    length1,len1,e,if_true]
  omega

theorem atOffset (d : Layout b) (x z : T 1) (n : t.length+3=C s) :
    Hit (short d x z t) (C s+P b+offset s-1) (back1 s (len1 b-C s-P b-offset s-1)) := by
  have m := SingleDualSize.range b
  rw [short,E]
  refine SingleSpot.left _ (n := P b+(offset s-1)) (SingleSpot.right _
    (SingleSpot.left _ (SingleSpot.right _ (SingleSpot.right _ (early _ _ (whereK d x))))
      (by rw [lengthSL]))) ?_
  simp only [prefix3,List.length_append,List.length_cons,List.length_nil]
  omega

end FrontierResearch.SingleDualShort
