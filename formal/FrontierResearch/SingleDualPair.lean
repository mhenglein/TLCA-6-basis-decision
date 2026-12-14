import FrontierResearch.SingleDualProtect

/-! Pairs of controls disappear at U Y. A lone L before a variable argument supplies the longer of the two lists. -/
namespace FrontierResearch.SingleDualPair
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

open SingleDualCalls (LL LV LY YL VW)
open SingleDualProtect (LW hold)

def Atom (d : Layout b) (a : T 1) := a=d.L ∨ a=V0 d ∨ a=pad 2 (U s)
def Main (d : Layout b) (x : T 1) := U s ⬝ Y d x
def extra (d : Layout b) (x : T 1) := W0 d x ++ [Y d x]

theorem longer (d : Layout b) (x : T 1) : Writes (Main d x ⬝ d.L) (extra d x) := by
  intro v
  rw [extra,W0,append,append]
  exact (fire b.d (Y d x) d.L v).trans
    (.ap ((Conv.ap (LY d x) (spellY d x v)).trans (d.writesA _)) (.refl _))

theorem consume (h : Atom d a) (x : T 1) : Conv (app a (W0 d x)) (U s) := by
  rcases h with rfl|rfl|rfl
  · exact LW d x
  · exact VW d x
  exact hold d x

theorem pair (g : Atom d a) (h : Atom d y) (x : T 1) :
    Conv (Main d x ⬝ a ⬝ y) (Main d x) := by
  have v := select s (Y d x) (U s) y
  rw [M2 b.d] at v
  rcases g with rfl|rfl|rfl
  · refine (longer d x y).trans ?_
    rw [extra,append]
    exact .ap (consume h x) (.refl _)
  · refine (fire b.d _ _ _).trans ?_
    have j := fire b.d d.L (Y d x) (spell (Y d x) y s.w)
    have i := (Conv.ap (Conv.ap (YL d x) (Conv.refl (spell d.L (spell (Y d x) y s.w) s.w))) (Conv.refl d.L))
    exact .ap (j.trans (i.trans ((k_two _ _).ap (.refl _) |>.trans (k_two _ _)))) (.refl _)
  exact v

end FrontierResearch.SingleDualPair
