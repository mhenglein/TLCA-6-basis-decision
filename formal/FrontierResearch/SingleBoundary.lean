import FrontierResearch.SingleDecision
import FrontierResearch.SingleRetract
import FrontierResearch.SingleSuffix

/-! A stronger necessary shape and a complete test when the child
containing the second older parameter comes last. -/
namespace FrontierResearch.SingleBoundary
open TriadRows (Row)
open LastBlock (basis)
open SingleShape

theorem inner (h : Complete (basis (nest i ps qs rs))) :
    ∃ before, qs = before ++ [dot] := by
  rcases List.eq_nil_or_concat qs with e | ⟨vs,q,e⟩
  · have a := needs_inner h
    rw [e] at a
    cases a
  rw [List.concat_eq_append] at e
  subst qs
  cases q with
  | leaf j => match j with
    | none => exact ⟨vs,rfl⟩
  | fork p q => exact (SingleSuffix.blocked i ps vs rs p q h).elim

theorem necessary (o : once c) (h : Complete (basis c)) :
    ∃ i ps qs rs, c = nest i ps (qs ++ [dot]) rs ∧ (ps ≠ [] ∨ rs ≠ []) := by
  obtain ⟨i,ps,qs,rs,rfl,_,outer⟩ := position o h
  obtain ⟨vs,rfl⟩ := inner h
  exact ⟨i,ps,vs,rs,rfl,outer⟩

/-- Both orders, arbitrary x-only blocks, including the two empty lists
as inputs. The outer list merely has to be nonempty. -/
theorem exact_last (i : Bool) (ps qs : List Block) :
    Complete (basis (nest i ps qs [])) ↔ ps ≠ [] ∧ ∃ before, qs = before ++ [dot] := by
  constructor
  · intro h
    exact ⟨(needs_outer h).resolve_right (fun e => e rfl),inner h⟩
  · rintro ⟨n,vs,rfl⟩
    obtain ⟨ws,p,e⟩ := (List.eq_nil_or_concat ps).resolve_left n
    rw [List.concat_eq_append] at e
    rw [e]
    exact SingleRetract.complete i ws vs p

theorem outer_square (i : Bool) :
    Complete (basis (nest i [.fork dot dot] [dot] [])) :=
  (exact_last _ _ _).mpr ⟨(by intro e; cases e),[],rfl⟩

theorem inner_square (i : Bool) :
    ¬ Complete (basis (nest i [dot] [dot,.fork dot dot] [])) :=
  SingleSuffix.blocked i [dot] [dot] [] dot dot

end FrontierResearch.SingleBoundary
