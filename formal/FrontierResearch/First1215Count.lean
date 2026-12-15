import FrontierResearch.First1215Iteration

/-! Exact multiplicities. Evaluate the size formulas, never the literal
multi-million-leaf body. The kernel checks the numeric calculations. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open SingleArbitrary1215 (series tally universal copies)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

def lengthOf (m : CL) := code Nat.add 3 67 m

theorem addCalc (x y : Nat) : Nat.add x y = x + y := rfl

theorem countStep (b : Nat) :
    star Nat.add 3 67 (lengthOf Turing.next) b = b + 36496 := by
  have h : lengthOf Turing.next = 35757 := rfl
  rw [h]
  simp only [star,pair,single,make,pad,addCalc,tag]
  omega

set_option maxRecDepth 6000 in
theorem countUniversal : lengthOf universal = 15607021 := rfl

theorem sizeData (i : Nat) : lengthOf (tally i) = 301 + 36496*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change star Nat.add 3 67 (lengthOf Turing.next) (lengthOf (tally i)) = _
    rw [countStep,ih,Nat.mul_succ,Nat.add_assoc]

theorem countExpand (m : CL) :
    expand Nat.add m 1 0 0 = lengthOf m + 6914 := by
  unfold expand front program test
  change Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 1) 1) (middle Nat.add 3 67 1
    (inner Nat.add 3 67 (tag Nat.add 3 18)
      (pick Nat.add 3 67 (star Nat.add 3 67 (star Nat.add 3 67 (lengthOf m) 301) 3) 3) 0)))
    (instruction Nat.add 1)) 1) (field Nat.add 1) = _
  generalize lengthOf m = b
  have r : instruction Nat.add 1 = 3653 := rfl
  simp only [middle,repeatUse,pad,use,inner,pick,select,star,pair,single,make,key,first,second,field,
    r,addCalc,tag]
  omega

theorem sizeFamily (i : Nat) :
    hits fst (body (series i)) = 15614975 + 36496*i := by
  apply Eq.trans ((countMap fst).expand (series i) (A := 1) (T := 0) (X := 0) rfl rfl rfl)
  rw [countExpand]
  change star Nat.add 3 67 (lengthOf universal) (lengthOf (tally i)) + 6914 = _
  rw [countUniversal,sizeData]
  simp only [star,pair,single,make,pad,addCalc,tag]
  omega

theorem multiplicities (i : Nat) :
    let d := envelope (copies block seed i)
    hits fst d = 15614975 + 36496*i ∧ hits snd d = 1 ∧ hits thd d = 1 := by
  rw [exactFamily]
  exact ⟨sizeFamily _,(promised _).2⟩

end FrontierResearch.First1215
