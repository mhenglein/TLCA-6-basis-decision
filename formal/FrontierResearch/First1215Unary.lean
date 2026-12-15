import FrontierResearch.First1215Count

/-! Even when the input supplies only the iteration index, or only the
actual multiplicity of the first argument in unary, the answer for the
specified body is undecidable. This is not a test for arbitrary bodies
of the same size. -/
namespace FrontierResearch.First1215
open Diagonal Bracket Bracket.E

open Turing (TM Runs digitCode)
open Binary (tape)
open SinglePayload (hits)
open SingleFollow (fst)
open SingleArbitrary1215 (affineTape ones series)

def Answers (M : TM n a) (xs : List Bool) (i : Nat) :=
  ∃ b, Runs M xs b ∧ (b = true ↔ Complete (input (series i)))

theorem unaryUndecidable (M : TM n a) (ok : ∀ i, Answers M (ones i) i) : False := by
  apply impossibleIndex M (affineTape M 0 1)
  intro d
  rw [Nat.one_mul,Nat.zero_add]
  exact ok _

theorem multiplicityUndecidable (M : TM n a)
    (ok : ∀ i, Answers M (ones (hits fst (body (series i)))) i) : False := by
  apply impossibleIndex M (affineTape M 15614975 36496)
  intro d
  have h := ok (encode d)
  rw [sizeFamily] at h
  exact h

end FrontierResearch.First1215
