import FrontierResearch.SinglePaired
import FrontierResearch.SingleNoLead
import FrontierResearch.SingleSimple
import FrontierResearch.SingleEqual

/-! For U a b z = b {a}^m (a^J z) {a}^R, J and R positive, only m=0 and J=R=1 fails. The test for two single-use parameters now has no construction premise. -/
namespace FrontierResearch.SinglePowers
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleMany (rule)
open SingleSimple (accepts Promise Typed Occurrences)
open LastBlock (basis)

theorem powers : SingleRecognize.Powers := by
  intro m j r h
  by_cases g : r < j
  · exact SingleProject.complete _ _ _ g
  cases r with
  | zero =>
    have e : j = 0 := by omega
    subst j
    exact (SingleEqual.complete m).mpr (by omega)
  | succ r =>
    let s : Counts := ⟨j+1,r+2,by omega,by omega⟩
    cases m with
    | zero => exact SingleNoLead.complete s
    | succ m =>
      exact SinglePaired.complete ⟨s,m+1,by omega,by dsimp [s]; omega⟩

theorem classify (m j r : Nat) : Complete (basis (rule m (j+1) r)) ↔ 0 < m+j+r := by
  refine ⟨?_,powers _ _ _⟩
  intro h
  by_cases a : 0 < m+j+r
  · exact a
  · have e : j = 0 := by omega
    have f : r = 0 := by omega
    subst j r
    exact (SingleEqual.complete m).mp h

theorem sufficient (a : accepts c) : Complete (basis c) := SingleSimple.sufficient powers a

theorem decision (h : Promise c) : Complete (basis c) ↔ accepts c :=
  SingleSimple.decision powers h

theorem typed (t : Typed c) (o : Occurrences c) : Complete (basis c) ↔ accepts c :=
  SingleSimple.typed powers t o

end FrontierResearch.SinglePowers
