import FrontierResearch.SingleLeaf

/-! Once there is any wrapper of depth at least two, completeness for
U a b z = b (a z) R[z] is decidable from the leaf parities of R. -/
namespace FrontierResearch.SingleParity
open SingleRear SingleTriple SingleLeaf
open SingleShape (Block)
open SingleRetract (degrees)
open SingleDepth (target)
open LastBlock (basis last)

variable {r : Block} {k : Nat}

theorem necessary (h : Complete (basis (rule r))) : chosen true r := by
  have e : ¬ SinglePath.aligned false (rule r) := fun v => SinglePath.odd v h
  change ¬ (true && SinglePath.aligned true (last r)) = true at e
  simp only [absence,Bool.true_and,Bool.not_eq_true] at e
  simpa using e

theorem of_three (a : chosen true r) (t : Depth r 3) : Depth r 2 := by
  have sp : degrees r = 2*(degrees r / 2) ∨ degrees r = 2*(degrees r / 2)+1 := by omega
  rcases sp with e | e
  · obtain ⟨s⟩ := obtain_kit t e
    exact SingleRear.up (identity s a) t
  exact odd_spine t e

theorem of_depth (a : chosen true r) (d : Depth r k) (lo : 2 ≤ k) :
    Complete (basis (rule r)) := by
  let i := (k-2)/2
  have eq : k = 2*i+2 ∨ k = 2*i+3 := by unfold i; omega
  apply done
  rcases eq with e | e
  · rw [e] at d
    exact down d
  rw [e] at d
  exact of_three a (down d)

theorem with_wrapper (d : Depth r k) (lo : 2 ≤ k) :
    Complete (basis (rule r)) ↔ chosen true r :=
  ⟨necessary,fun a => of_depth a d lo⟩

theorem criterion (r : Block) :
    Complete (basis (rule r)) ↔ chosen true r ∧ ∃ d, 2 ≤ d ∧ Depth r d :=
  ⟨fun h => ⟨necessary h,2,Nat.le_refl _,SingleDepth.supply (h (target 2)) 0⟩,by
    rintro ⟨a,d,n,p⟩
    exact of_depth a p n⟩

theorem trace (r : Block) :
    Complete (basis (rule r)) ↔ chosen true r ∧ ∃ d, 2 ≤ d ∧ SingleProbe.Test (rule r) d := by
  rw [criterion]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨d,n,p⟩
    exact ⟨d,n,SingleProbe.forward (closed p)⟩
  rintro ⟨d,n,p⟩
  exact ⟨d,n,SingleDepth.supply ((SingleProbe.exact_test _ _).mpr p) 0⟩

end FrontierResearch.SingleParity
