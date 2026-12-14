import FrontierResearch.SingleDualExit

/-! Construct the state from an arbitrary input using only the three ordinary controls. An even number of transitions returns to the starting state. -/
namespace FrontierResearch.SingleDualChain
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

theorem value (d : Layout b) (o : Good s p) : Flow s p (Y d) := by
  have u : Flow s p (fun x => pad s.m (U s ⬝ x)) := join (firstAt b.d o) (SingleDualFlow.padding b.d p s.m)
  intro y g
  exact join u (applyAt b.d o (old_ap (old_u _) d.oldM)) g

theorem create (d : Layout b) (o : Good s p) : Flow s p (start d) := by
  have h : Flow s p (Main d) := join (value d o) (firstAt b.d o)
  intro y g
  cases e : lastD s.w
  · have v : Flow s p (fun x => U s ⬝ d.L ⬝ Main d x) := join h (applyAt b.d o (old_ap (old_u _) d.oldL))
    exact SingleDualFlow.replace v (G := start d) (by intro x;rw [start,e];exact .refl _) g
  exact SingleDualFlow.replace h (G := start d) (by intro x;rw [start,e];exact .refl _) g

theorem pack (d : Layout b) :
    ∃ q t, Good s q ∧ Valid s (fixedP s) t ∧
      ∀ x, Conv (q ⬝ x) (app (recvr d ⬝ start d x) t) := by
  have u : Good s (recvr d) := allowed (old_ap (old_u _) d.oldL) (old_u _)
  exact create d (old_pad _ (old_k _)) u

theorem addK (c : Case s) (o : Good s f) (n : Nat) :
    ∃ q, Good s q ∧ ∀ x, Conv (q ⬝ x) (app (f ⬝ pad n x) (copies k n)) := by
  induction n generalizing f with
  | zero => exact ⟨f,o,fun _ => .refl _⟩
  | succ n ih =>
    obtain ⟨q,u,v⟩ := ih o
    refine ⟨_,allowed (old_k _) u,fun x => ?_⟩
    rw [final,append,SingleLength.pad_add]
    have r := (SingleDualBase.run c k q x).trans (.ap (.ap (.refl _) (padK c.b x)) (.refl _))
    exact r.trans (.ap (v _) (.refl _))

theorem addValid (h : Valid s p l) (n : Nat) : Valid s p (l++copies k n) := by
  intro a v
  rcases List.mem_append.mp v with u|u
  · exact h a u
  exact .inl (List.eq_of_mem_replicate u)

theorem runEven {l : Terms} {z : T 1} (h : State d x i z) (v : Valid s (fixedP s) l) (e : l.length%2=0) :
    ∃ z', State d x i z' ∧ Conv (app (G d z) l) (G d z') := by
  match l with
  | [] => exact ⟨_,h,.refl _⟩
  | [_] => contradiction
  | a::p::r =>
    have g := (reset h (v a (by simp))).trans (receive d z)
    have m := (reset (step h) (v p (by simp))).trans (receive d _)
    have u := step (step h)
    rw [twice] at u
    rw [List.length_cons,List.length_cons] at e
    have t : Valid s (fixedP s) r := fun y j => v y (by simp [j])
    obtain ⟨z',w,q⟩ := runEven u t (by omega)
    exact ⟨_,w,(lift ((Conv.ap g (.refl p)).trans m) r).trans q⟩

theorem runOdd (h : State d x i z) (v : Valid s (fixedP s) l) (e : l.length%2=1) :
    ∃ z', State d x i z' ∧ Conv (app (recvr d ⬝ z) l) (G d z') := by
  cases l with
  | nil => contradiction
  | cons a t =>
    have g := (reset (step h) (v a (by simp))).trans (receive d _)
    have u := step (step h)
    rw [twice] at u
    rw [List.length_cons] at e
    have r : Valid s (fixedP s) t := fun y j => v y (by simp [j])
    obtain ⟨z',w,q⟩ := runEven u r (by omega)
    exact ⟨_,w,(lift ((Conv.ap (receive d z) (.refl a)).trans g) t).trans q⟩

end FrontierResearch.SingleDualChain
