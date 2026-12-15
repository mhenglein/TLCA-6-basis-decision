import FrontierResearch.First1215Unary
import FrontierResearch.First1215Halt

/-! Direct many-one reduction to the one-parameter family. Constant
programs ignore their own code, which permits arbitrary padding. -/
namespace FrontierResearch.First1215
open Diagonal Bracket Bracket.E

open Turing (TM Runs)
open TriadRows (Row)
open SinglePayload (hits)
open SingleFollow (fst snd thd)
open SingleArbitrary1215 (copies series atConstant indexOf largeConstant Once AnyOnce)

/-- The only varying part of the body. -/
def rowAt (i : Nat) := envelope (copies block seed i)
def question (i : Nat) := Complete [⟨3,rowAt i⟩,K]
theorem atSeries (i : Nat) : question i ↔ Complete (input (series i)) := by
  unfold question rowAt
  rw [exactFamily]
  rfl

theorem seriesHalts (M : TM n a) (xs : List Bool) :
    question (indexOf M xs) ↔ ∃ b, Runs M xs b := by
  refine (atSeries _).trans ((acceptsFrom (Halting.forgetBit M) xs (atConstant _)).trans ?_)
  exact ⟨fun h => Halting.back M h,fun ⟨_,h⟩ => Halting.forward h⟩

theorem bothUnbounded (i : Nat) :
    (∃ j, i < j ∧ question j) ∧ (∃ j, i < j ∧ ¬ question j) := by
  obtain ⟨j,l,y⟩ := largeConstant i (numeral 0)
  obtain ⟨k,u,z⟩ := largeConstant i (numeral 1)
  exact ⟨⟨j,l,(atSeries j).mpr (zero y)⟩,⟨k,u,fun h => one z ((atSeries k).mp h)⟩⟩

/-- All witnesses fixed before quantifying over machines and indices. -/
theorem fixedContexts :
    ∃ (C D : Row → Row) (E : Row), AnyOnce C ∧ Once OnlyT D ∧ OnlyT E ∧
      (∀ i, let d := C (copies D E i)
            hits fst d = 15614975 + 36496*i ∧ hits snd d = 1 ∧ hits thd d = 1) ∧
      (∀ {n a} (M : TM n a), (∀ i, Turing.Correct M [⟨3,C (copies D E i)⟩,K]) → False) :=
  ⟨envelope,block,seed,envelopeOnce,blockOnce,seedOnly,multiplicities,
    fun M => oneBlockUndecidable M⟩

end FrontierResearch.First1215
