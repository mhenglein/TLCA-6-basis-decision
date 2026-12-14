import FrontierResearch.SingleCopy
import FrontierResearch.SingleProbe
import FrontierResearch.SingleProject

/-! A uniform projection test. This is an equivalence with finite trace
existence. It does not give a computable bound on the tree or trace. -/
namespace FrontierResearch.SingleCriterion
open SingleShape SingleTail SingleCopy SingleProbe
open TriadRows (Row)
open LastBlock (basis)
open SingleDepth (target)
open SingleTrace (Path F X)

theorem criterion (d : Form) :
    Complete (basis (row d)) ↔
      allowed d ∧ Represents (basis (row d)) (target (d.rest.length+2)) := by
  constructor
  · intro h
    refine ⟨?_,h _⟩
    cases d with
    | mk i ps qs r rs =>
      cases i with
      | true => exact .inl rfl
      | false =>
        refine .inr ?_
        intro e
        change ps = [] at e
        subst ps
        exact SinglePrefix.unpadded _ _ h
  · exact fun ⟨ok,e⟩ => complete ok e

theorem trace (d : Form) :
    Complete (basis (row d)) ↔ allowed d ∧ Test (row d) (d.rest.length+2) := by
  rw [criterion,exact_test]

/-- Arbitrary x multiplicity. The first disjunct is unconditional.
In the second disjunct the inner list ends in x and the outer list
has at least one trailing block. -/
theorem last (o : once c) :
    Complete (basis c) ↔
      (∃ i ps qs r, c = SingleRetract.row i ps qs r) ∨
      (∃ d, c = row d ∧ allowed d ∧ Test c (d.rest.length+2)) := by
  constructor
  · intro h
    obtain ⟨i,ps,qs,rs,rfl,out⟩ := SingleBoundary.necessary o h
    cases rs with
    | nil =>
      obtain ⟨vs,r,e⟩ := (List.eq_nil_or_concat ps).resolve_left
        (out.resolve_right (fun a => a rfl))
      rw [List.concat_eq_append] at e
      exact .inl ⟨i,vs,qs,r,by rw [e]; rfl⟩
    | cons r rs =>
      let d := Form.mk i ps qs r rs
      exact .inr ⟨d,rfl,(trace d).mp h⟩
  · rintro (⟨i,ps,qs,r,rfl⟩ | ⟨d,rfl,h⟩)
    · exact SingleRetract.complete i ps qs r
    · exact (trace d).mpr h

theorem remaining :
    Complete (basis SingleThree.remaining) ↔
      ∃ p, SingleStore.closed p ∧ Path SingleThree.remaining (p ⋄ F ⋄ X ⋄ X) F := by
  let d := Form.mk true [] [] (.fork dot dot) []
  exact (trace d).trans ⟨fun h => h.2,fun h => ⟨.inl rfl,h⟩⟩

theorem earlier (m j r : Nat) :
    let c := SingleMany.rule m (j+1) r
    Complete (basis c) ↔ Test c ((r+1)/(j+1)+1) :=
  (SingleProject.criterion m j r).trans (exact_test _ _)

end FrontierResearch.SingleCriterion
