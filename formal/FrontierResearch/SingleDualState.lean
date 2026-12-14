import FrontierResearch.SingleDualPair

/-! State is a property of the actual transformed operator. We only use a list identity on an applied argument, or an explicit conversion in the short case. -/
namespace FrontierResearch.SingleDualState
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

def headAt (d : Layout b) (x : T 1) : Bool → T 1
  | false => Main d x
  | true => Main d x ⬝ d.L

def E (d : Layout b) (x : T 1) : Bool → Terms
  | false => SL d ++ [Y d x, spell (Y d x) d.L s.w, Y d x]
  | true => SL d ++ (W0 d x ++ [Y d x,d.L])

def State (d : Layout b) (x : T 1) (i : Bool) (z : T 1) : Prop :=
  if lastD s.w then
    if i then Conv z (Main d x) else Writes z (extra d x)
  else Writes z (E d x i)

def G (d : Layout b) (z : T 1) := U s ⬝ z ⬝ V0 d

def start (d : Layout b) (x : T 1) :=
  if lastD s.w then Main d x else U s ⬝ d.L ⬝ Main d x

theorem respond (d : Layout b) (x y : T 1) (i : Bool) :
    Conv (headAt d x i ⬝ spell d.L y s.w ⬝ d.L) (app y (E d x i)) := by
  cases i
  · rw [E,append]
    exact (fire b.d _ _ _).trans (lift (spellL d y) [Y d x,spell (Y d x) d.L s.w,Y d x])
  rw [E,append,append]
  have c := longer d x (spell d.L y s.w)
  rw [extra,append] at c
  exact .ap (c.trans (.ap (lift (spellL d y) _) (.refl _))) (.refl _)

theorem beginAt (d : Layout b) (x : T 1) : State d x true (start d x) := by
  unfold State start
  cases lastD s.w
  · intro y
    exact (fire b.d _ _ _).trans (respond d x y true)
  exact .refl _

theorem actL (h : State d x i z) : Conv (z ⬝ d.L) (headAt d x i) := by
  unfold State at h
  have l : Atom d d.L := .inl rfl
  have a : Atom d (pad 2 (U s)) := .inr (.inr rfl)
  cases g : lastD s.w
  · rw [g] at h
    refine (h _).trans ((respond d x d.L i).symm.trans
      ((Conv.ap (Conv.ap (.refl _) (SingleDualCalls.LL d)) (.refl _)).trans ?_))
    cases i
    · exact pair a l x
    exact .ap (pair l a x) (.refl _)
  rw [g] at h
  cases i
  · exact (h _).trans ((longer d x d.L).symm.trans (pair l l x))
  exact .ap h (.refl _)

theorem asList (h : State d x i z) (y : T 1) :
    Conv (G d z ⬝ y) (app (spell z y s.w) (E d x i ++ [z])) := by
  rw [append]
  exact (fire b.d _ _ _).trans
    (.ap ((fire b.d d.L z _).trans
      ((lift (actL h) [spell d.L (spell z y s.w) s.w,d.L]).trans (respond d x _ i))) (.refl _))

theorem receive (d : Layout b) (z : T 1) :
    Conv (recvr d ⬝ z) (G d (spell (V0 d) z s.w)) := SingleDualBase.run b.d _ _ _

end FrontierResearch.SingleDualState
