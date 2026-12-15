import FrontierResearch.Last1215Writer

/-! Repetition counts in the printed inputs. The fixed machine code and
the Scott increment are evaluated arithmetically, without unfolding the
whole body or resorting to an unchecked native decision. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open SingleArbitrary1215 (series tally universal selfInput atConstant indexOf largeConstant)
open Turing (TM Runs Correct)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

def leaves (m : CL) := encode Nat.add 2 15 m

theorem tallyNext : leaves Turing.next = 6865 := rfl

set_option maxRecDepth 3600 in
theorem leavesUniversal : leaves universal = 2992623 := rfl

theorem plus (a b : Nat) : Nat.add a b = a+b := rfl

theorem leavesApp (f x : CL) :
    leaves (.ap f x) = leaves f + leaves x + 132 := by
  change node Nat.add 2 15 (leaves f) (leaves x) = _
  simp only [node,pair,readout,tag,pad,plus]
  omega

theorem leavesTally (i : Nat) : leaves (tally i) = 67 + 6997*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change leaves (.ap Turing.next (tally i)) = _
    rw [leavesApp,tallyNext,ih,Nat.mul_succ]
    omega

theorem numberPad (a i b : Nat) : pad Nat.add a i b = b+a*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pad,ih,Nat.mul_succ,plus];omega

theorem numberTrail (a i b : Nat) : trail Nat.add a i b = b+a*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [trail,ih,Nat.mul_succ,plus,Nat.add_assoc]

theorem numberTest (m : CL) : test Nat.add 2 15 m = leaves m + 837 := by
  change invoke Nat.add 2 15 (leaves m) (initial Nat.add 2 15) = _
  have i : initial Nat.add 2 15 = 473 := rfl
  rw [i]
  simp only [invoke,call,runner,marker,table,data,pair,readout,tag,numberPad,plus]
  omega

theorem numberBody (m : CL) (h : Nat) :
    expand Nat.add 0 0 1 m h = 5*leaves m + 4*h + 20427 := by
  have sw : switch Nat.add 2 15 1 = 3227 := rfl
  have ls : layers Nat.add 2 15 1 5 = 12948 := rfl
  change 0+(0+1)+trail Nat.add 2 (h+32)
    (switch Nat.add 2 15 1 + pad Nat.add (test Nat.add 2 15 m) 5
    (pad Nat.add 2 h (layers Nat.add 2 15 1 5))) + 2 = _
  rw [sw,ls,numberTest,numberTrail,numberPad,numberPad]
  omega

theorem sizeFamily (i : Nat) : hits thd (rowAt i) = 14990649 + 35033*i := by
  have r : Morph (@Body.fork 3) Nat.add (fun d j => hits thd d = j) :=
    ⟨(SingleArbitrary1215.countMap thd).ap⟩
  refine Eq.trans (r.expand (a := kr) (b := gr) (z := hole)
    (A := 0) (B := 0) (Z := 1) rfl rfl rfl (series i) (width i)) ?_
  unfold series width half
  rw [numberBody,leavesApp,leavesUniversal,leavesTally]
  omega

theorem multiplicities (i : Nat) :
    hits fst (rowAt i) = 1 ∧ hits snd (rowAt i) = 1 ∧
    hits thd (rowAt i) = 14990649 + 35033*i :=
  ⟨(promised _ _).1,(promised _ _).2.1,sizeFamily i⟩

end FrontierResearch.Last1215
