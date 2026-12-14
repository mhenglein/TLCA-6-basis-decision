import FrontierResearch.SingleDualChain

/-! Choose a long padding run of the required parity. Its length can absorb the exit cost and arbitrarily many further inputs. -/
namespace FrontierResearch.SingleDualAction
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

open SingleDualFlow (Flow Valid join)
open SingleDualOperations (firstAt applyAt)
open SingleDualSwitch (step advance twice)
open SingleDualState (receive beginAt)
open SingleDualExit (gate debt oldGate costGate)

open SingleDualChain (pack addK addValid runOdd)

theorem combine (d : Layout b) (o : Good s f) (h : Valid s (fixedP s) l)
    (q : ∀ x, Conv (f ⬝ x) (app (recvr d ⬝ start d x) l)) (n : Nat)
    (e : (l.length+(debt b+n))%2=1) :
    ∃ p, Good s p ∧ ∀ x, Added (pad (debt b+n) (spell (gate b) x s.w)) (debt b) (p ⬝ x) := by
  let c := debt b+n
  obtain ⟨y,u,w⟩ := addK b.d o c
  refine ⟨_,allowed (oldGate b) u,fun x => ?_⟩
  let r := spell (gate b) x s.w
  have g := (w r).trans (SingleList.take (q (pad c r)) (copies k c))
  obtain ⟨z,h',i⟩ := runOdd (beginAt d (pad c r)) (addValid h c) (by rw [List.length_append,size];exact e)
  have j := (SingleDualBase.run b.d (gate b) y x).trans (.ap (g.trans i) (.refl _))
  exact before (SingleDualExit.exit h') j

theorem action (d : Layout b) (m : Nat) :
    ∃ p n, Good s p ∧ m ≤ n ∧ SingleNet.Action p n (cost s) := by
  obtain ⟨f,l,o,h,q⟩ := pack d
  let n := m+m+l.length+debt b+1
  obtain ⟨p,r,v⟩ := combine d o h q n (by unfold n;omega)
  refine ⟨p,n,r,by unfold n;omega,?_⟩
  apply SingleList.act
  intro x t e
  have j := merge (v x) (SingleList.count _ t)
  rw [e] at j
  exact before (costGate b x) (SingleTail.finish j)

theorem complete (c : Case s) : Complete (LastBlock.basis (row s)) := by
  obtain ⟨b,⟨d⟩⟩ := SingleDualBuild.choose c
  obtain ⟨p,n,u,a,h⟩ := action d (cost s+D s+R s+1)
  have q : D s+R s < J s*(n-cost s) :=
    Nat.le_trans (show D s+R s+1 ≤ n-cost s by omega)
      (Nat.le_mul_of_pos_left _ (positive _))
  exact SingleOneCriterion.sufficient c.v (SingleWordDepth.deepen c.b u h q)

end FrontierResearch.SingleDualAction
