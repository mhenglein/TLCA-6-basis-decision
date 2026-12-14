import FrontierResearch.SingleSignalExamples

/-! The last operand forces all six initial instructions. -/
namespace FrontierResearch.SingleSignalForced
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
open SingleSignalExamples (P zz Z base family feed program onP start fits guard)

theorem needs {c : Cmd} (h : response n j c = .guard 6) : j = 6 := by
  cases c with
  | use up =>
    rw [response] at h
    split at h
    · cases up <;> simp [applyOp] at h; exact h
    contradiction
  | give m up =>
    rw [response] at h
    split at h
    · contradiction
    split at h
    · cases up <;> simp [applyOp] at h; exact h
    split at h <;> contradiction

theorem last (h : combine f a b = .guard 6) : b = .value 6 := by
  cases a with
  | unknown | guard => contradiction
  | value i =>
    cases b with
    | value j =>
      rw [combine] at h
      split at h
      · exact congrArg Tag.value (needs h)
      contradiction
    | _ => contradiction
  | padded m up =>
    cases m with
    | succ => contradiction
    | zero =>
      cases b with
      | value j =>
        cases up <;> simp [combine,applyOp] at h
        exact congrArg Tag.value h
      | _ => cases up <;> contradiction

theorem forward (h : combine f (.value 0) b = .value (n+1)) :
    b = .value n ∧ f n = .use true := by
  cases b with
  | value j =>
    rw [combine] at h
    split at h
    · cases e : f j with
      | give m up => rw [e] at h; simp [response] at h
      | use up =>
        rw [e] at h
        cases up <;> simp [response,applyOp] at h
        subst j
        exact ⟨rfl,e⟩
    contradiction
  | _ => contradiction

theorem initial (h : compute f (right n) = .value n) (l : j < n) : f j = .use true := by
  induction n with
  | zero => exfalso;omega
  | succ n ih =>
    have w := forward (f := f) (b := compute f (right n)) h
    by_cases e : j=n
    · subst j; exact w.2
    exact ih w.1 (by omega)

theorem lower (g : compute f P = .value 6) : compute f zz = .value 1 ∧ compute f Z = .unknown := by
  have d := initial g (j := 0) (by decide)
  have e := initial g (j := 1) (by decide)
  have w : compute f zz = .value 1 := by
    change response 0 0 (f 0) = _
    rw [d];rfl
  refine ⟨w,?_⟩
  rw [Z,compute,w]
  change response 1 1 (f 1) = _
  rw [e];rfl

end FrontierResearch.SingleSignalForced
