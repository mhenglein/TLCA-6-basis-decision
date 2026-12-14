import FrontierResearch.SingleDiagonal

/-! All three choices of the doubled input. No promise of simple typing. -/
namespace FrontierResearch.SingleAll
open SingleFour (early loop)
open LastBlock (basis shape shape_complete)
open TriadRows (Row)

theorem earlier (e : early c) (v : Complete (basis c)) : c = loop := by
  rcases SingleFour.earlier e v with rfl | rfl | t
  · exact (SingleDiagonal.base false v).elim
  · exact (SingleDiagonal.base true v).elim
  · exact t

def doubled (c : Row) :=
  early c ∨ (SingleShape.once c ∧ SingleDecision.copies c = 2)

/-- All four-leaf bodies with counts 2,1,1 in any order. The last
disjunct isolates the case settled separately in SingleLoopBasis. -/
theorem reduce (e : doubled c) :
    Complete (basis c) ↔ c = S.body ∨ c = shape true [] [] ∨
      (c = loop ∧ Complete (basis loop)) := by
  constructor
  · intro v
    rcases e with a | ⟨o,n⟩
    · have h := earlier a v
      exact .inr (.inr ⟨h,h ▸ v⟩)
    · exact ((SingleDecision.sixty o n).mp v).imp_right Or.inl
  · rintro (rfl | rfl | ⟨rfl,h⟩)
    · exact shape_complete false [] []
    · exact shape_complete true [] []
    · exact h

end FrontierResearch.SingleAll
