import FrontierResearch.Last1215Halt
import FrontierResearch.SingleArbitrary1215Index

/-! Only one natural number varies. The new tallies increase the
two padding lengths together. All source depth bounds are syntactic. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open SingleArbitrary1215 (series tally universal selfInput atConstant indexOf largeConstant)
open Turing (TM Runs Correct)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

def branch (a b : Nat) := max a b + 1

theorem depthMap : Morph (@Body.fork 3) branch (fun r n => depth r = n) := by
  constructor
  intro a b c d t v
  rw [depth,t,v]
  rfl

def dp (m : CL) := encode branch 1 6 m

theorem readDepth (a b : Nat) :
    readout branch 1 6 a b = max 9 (max (a+4) (b+3)) := by
  simp only [readout,branch,← Nat.add_max_add_right,Nat.max_assoc]
  omega

theorem padDepth (a i : Nat) :
    pad branch 1 (i+1) a = max 1 a + i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pad,ih,branch,Nat.max_eq_right (by omega)]
    rfl

theorem pairDepth (a b : Nat) :
    pair branch 1 6 a b = max 9 (max (a+8) (b+6)) := by
  rw [pair,readDepth,padDepth,padDepth]
  simp only [← Nat.add_max_add_right,Nat.max_assoc]
  omega

theorem nodeDepth (a b : Nat) :
    node branch 1 6 a b = max 15 (max (a+14) (b+12)) := by
  rw [node,pairDepth,pairDepth,show tag branch 1 2 = 3 from rfl]
  simp only [← Nat.add_max_add_right]
  omega

set_option maxRecDepth 5000 in
theorem testDepth (a : Nat) : invoke branch 1 6 a (initial branch 1 6) = max 69 (a+33) := by
  have j : initial branch 1 6 = 38 := rfl
  rw [j,invoke,call,marker,table,data,readDepth,padDepth,pairDepth,pairDepth,pairDepth]
  rw [show tag branch 1 19 = 20 from rfl,show runner branch 1 6 = 8 from rfl]
  simp only [branch,← Nat.add_max_add_right,Nat.max_assoc]
  omega

theorem heightOf (m : CL) : depth (start m) = max 69 (dp m + 33) := by
  have u := depthMap.test (k:=kRow) (g:=gRow) (K:=1) (G:=6) rfl rfl m
  exact u.trans (testDepth (dp m))

theorem forkDepth (a b : CL) :
    dp (.ap a b) = max 15 (max (dp a + 14) (dp b + 12)) :=
  nodeDepth (dp a) (dp b)

def fast : CL → Nat
  | .k => 9
  | .s => 10
  | .ap a b => max 15 (max (fast a + 14) (fast b + 12))

theorem fastEq (m : CL) : dp m = fast m := by
  induction m with
  | k | s => rfl
  | ap a b i j => rw [forkDepth,fast,i,j]

set_option maxRecDepth 4400 in
set_option maxHeartbeats 1200000 in
theorem universalDepth : dp universal = 1481 := by rw [fastEq];rfl

theorem tallyDepth (i : Nat) : dp (tally i) ≤ 139 + 12*i := by
  have t : dp Turing.next = 125 := by rw [fastEq];rfl
  induction i with
  | zero => exact show 9 ≤ 139 + 12*0 by decide
  | succ i ih =>
    change dp (.ap Turing.next (tally i)) ≤ _
    rw [forkDepth,t]
    omega

def half (i : Nat) := 764+6*i
def width (i : Nat) := 2*half i
def rowAt (i : Nat) := body (series i) (width i)
def family (i : Nat) := LastBlock.basis (rowAt i)
def question (i : Nat) := Complete (family i)

set_option maxRecDepth 5000 in
theorem room (i : Nat) : Enough (series i) (width i) := by
  have s : depth jump = 105 := by
    rw [show depth jump = switch branch 1 6 0 from depthMap.switch (k:=kRow) (g:=gRow) (z:=hole) rfl rfl rfl]
    rfl
  unfold Enough width half series
  rw [s,heightOf,forkDepth,universalDepth]
  have := tallyDepth i
  omega

theorem correct (i : Nat) : question i ↔ Accepts (series i) :=
  exactTest (room i)

theorem seriesHalts (M : TM n a) (xs : List Bool) :
    question (indexOf M xs) ↔ ∃ b, Runs M xs b :=
  (correct _).trans (acceptsFrom M xs (atConstant _))

theorem bothUnbounded (i : Nat) :
    (∃ j, i < j ∧ question j) ∧ (∃ j, i < j ∧ ¬question j) := by
  obtain ⟨j,l,y⟩ := largeConstant i (Diagonal.numeral 0)
  obtain ⟨v,w,z⟩ := largeConstant i (Diagonal.numeral 1)
  exact ⟨⟨j,l,(correct j).mpr (zero y)⟩,⟨v,w,fun h => one z ((correct v).mp h)⟩⟩

end FrontierResearch.Last1215
