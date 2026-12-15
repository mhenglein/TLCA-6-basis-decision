import FrontierResearch.SingleArbitrary1215Iteration

/-! Exact multiplicities. Evaluate the size formulas, never the literal
multi-million-leaf body. The kernel checks the numeric calculations. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open SinglePayload (hits)
open SingleFollow (fst snd thd)

def lengthOf (m : CL) := code Nat.add 3 58 m

theorem addCalc (x y : Nat) : Nat.add x y = x + y := rfl

theorem countStep (b : Nat) :
    star Nat.add 3 58 (lengthOf Turing.next) b = b + 19836 := by
  have h : lengthOf Turing.next = 19397 := rfl
  rw [h]
  simp only [star,pair,single,addCalc,tag]
  omega

set_option maxRecDepth 3000 in
theorem countUniversal : lengthOf universal = 8483981 := rfl

theorem sizeData (i : Nat) : lengthOf (tally i) = 125 + 19836*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change star Nat.add 3 58 (lengthOf Turing.next) (lengthOf (tally i)) = _
    rw [countStep,ih,Nat.mul_succ,Nat.add_assoc]

theorem countExpand (m : CL) :
    expand Nat.add m 0 1 0 = lengthOf m + 7112 := by
  unfold expand front program test
  change Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 1 (middle Nat.add 3 58 1
    (inner Nat.add 3 58 (dummy Nat.add 3 1)
      (pick Nat.add 3 58 (star Nat.add 3 58 (star Nat.add 3 58 (lengthOf m) 125) 3) 3) 0)))
    1) (instruction Nat.add 1)) 0) (field Nat.add 1) = _
  generalize lengthOf m = b
  have r : instruction Nat.add 1 = 3849 := rfl
  simp only [middle,repeatUse,pad,use,inner,pick,select,star,pair,single,key,first,second,dummy,field,
    r,addCalc,tag]
  omega

theorem sizeFamily (i : Nat) :
    hits snd (body (series i)) = 8491657 + 19836*i := by
  apply Eq.trans ((countMap snd).expand (series i) (A := 0) (T := 1) (X := 0) rfl rfl rfl)
  rw [countExpand]
  change star Nat.add 3 58 (lengthOf universal) (lengthOf (tally i)) + 7112 = _
  rw [countUniversal,sizeData]
  simp only [star,pair,single,addCalc,tag]
  omega

theorem multiplicities (i : Nat) :
    let d := envelope (copies block seed i)
    hits fst d = 1 ∧ hits snd d = 8491657 + 19836*i ∧ hits thd d = 1 := by
  rw [exactFamily]
  exact ⟨(promised _).1,sizeFamily _,(promised _).2.1⟩

end FrontierResearch.SingleArbitrary1215
