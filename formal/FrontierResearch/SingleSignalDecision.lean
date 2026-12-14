import FrontierResearch.SingleSignalCap
import FrontierResearch.SingleSignalSearch

/-! A finite search exact for existence of an accepting seven-command table. -/
namespace FrontierResearch.SingleSignalDecision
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

def check (r : Block) : Bool := decide (7 ≤ delta r) && search r (4*size r)

theorem allCuts (f : Code) (n i : Nat) : bounded (4*n) (cap n f i) := by
  unfold cap
  cases f i with
  | give => exact Nat.min_le_right _ _
  | use => trivial

theorem exactCheck (r : Block) : check r ↔ ∃ f, test r f := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,exactSearch]
  constructor
  · rintro ⟨_,f,_,h⟩
    exact ⟨f,h⟩
  rintro ⟨f,h⟩
  rw [preserve r f] at h
  exact ⟨need h,_,allCuts f (size r),h⟩

theorem complete (a : check r) : Complete (basis (rule r)) := by
  obtain ⟨f,b⟩ := (exactCheck r).mp a
  exact SingleSignalTest.complete b

def upToSix : Code := fun i => .use (decide (i<6))

theorem seven : test (right 7) upToSix := by decide

theorem throughEight (a : size r ≤ 8) : check r ↔ r = right 7 := by
  rw [exactCheck]
  constructor
  · rintro ⟨f,h⟩
    exact sharp h a
  rintro rfl
  exact ⟨_,seven⟩

end FrontierResearch.SingleSignalDecision
