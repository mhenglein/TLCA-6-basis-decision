import FrontierResearch.SingleSignalDecision

/-! Remove the weight precheck and derive bases with arbitrary erased blocks. -/
namespace FrontierResearch.SingleSignalExamples
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleBeaconBase

open SingleShape (Block dot)
open SingleSignalCode
open SingleSignalEval
open SingleSignalTest (test)
open SingleSignalPath (sharp need)
open SingleSignalSearch (bounded exactSearch search)
open SingleSignalCap (cut cap preserve)
open LastBlock (basis)
open SingleLeaf (size)
open SingleInnerPath (delta)
open SingleInnerDecision (right)
variable {r : Block} {f : Code}
open SingleSignalDecision (check exactCheck)
open SingleSignalWeight (weight)
variable {n m j : Nat} {a b : Tag}

theorem eligible (g : accepts r f) : 2 ≤ weight r := by
  cases r with
  | leaf => contradiction
  | fork x y =>
    cases x with
    | leaf =>
      cases y with
      | leaf =>
        change (match response 0 0 (f 0) with
          | .guard i => decide (i=6)
          | _ => false) = true at g
        cases e : f 0 with
        | use b => rw [e] at g;cases b <;> contradiction
        | give m u => rw [e] at g;simp [response] at g
      | fork => simp [weight]
    | fork l d =>
      have a := SingleSignalWeight.nonzero l d
      simp only [weight];omega

theorem fits (g : accepts r f) : test r f := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨eligible g,g⟩

theorem exactly (r : Block) : check r ↔ ∃ f, accepts r f := by
  rw [exactCheck]
  constructor
  · rintro ⟨f,a⟩
    simp only [test,Bool.and_eq_true] at a
    exact ⟨_,a.2⟩
  rintro ⟨f,a⟩
  exact ⟨_,fits a⟩

theorem result (w : compute f r = .guard 6) : accepts r f := by
  unfold accepts; rw [w]; rfl

theorem guard (w : accepts r f) : compute f r = .guard 6 := by
  unfold accepts at w
  split at w
  · obtain rfl := of_decide_eq_true w
    assumption
  contradiction

def P := right 6
def zz : Block := .fork dot dot
def Z : Block := .fork zz zz
def base : Block := .fork zz P

def feed (p : Block) : List Block → Block
  | [] => p
  | x::l => feed (.fork p x) l

def family (l : List Block) : Block := .fork (feed base l) P

def program (n : Nat) : Code :=
  fun j => if j<6 then .use true else .give (n+3) false

theorem onP (n : Nat) : compute (program n) P = .value 6 := rfl

theorem start (n : Nat) : compute (program n) base = .padded n false := by
  change response 1 6 (.give (n+3) false) = _
  rw [response,if_pos (by omega)]
  exact congrArg (fun t => Tag.padded t false) (by omega)

theorem spend (g : compute f r = .padded n false) (l : List Block) (b : l.length=n) :
    compute f (feed r l) = .padded 0 false := by
  subst n
  induction l generalizing r with
  | nil => exact g
  | cons x l ih =>
    rw [feed]
    apply ih
    rw [compute,g]; rfl

theorem pass (l : List Block) : test (family l) (program l.length) := by
  apply fits
  apply result
  rw [family,compute,spend (start l.length) l rfl,onP]
  rfl

theorem basisForList (l : List Block) : Complete (basis (rule (family l))) :=
  SingleSignalTest.complete (pass l)

end FrontierResearch.SingleSignalExamples
