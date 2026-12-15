import FrontierResearch.SingleArbitrary1215Unary
import FrontierResearch.SingleArbitrary1215Halt

/-! Direct many-one reduction to the one-parameter family. Constant
programs ignore their own code, which permits arbitrary padding. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal Bracket Bracket.E

open Turing (TM Runs)
open TriadRows (Row)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

/-- The only varying part of the body. -/
def rowAt (i : Nat) := envelope (copies block seed i)
def question (i : Nat) := Complete [⟨3,rowAt i⟩,K]
theorem atSeries (i : Nat) : question i ↔ Complete (input (series i)) := by
  unfold question rowAt
  rw [exactFamily]
  rfl

def indexOf (M : TM n a) (xs : List Bool) := encode (.ap .k (source (Halting.forgetBit M) xs))

theorem atConstant (m : CL) : Eqv (series (encode (.ap .k m))) m :=
  (selfInput _).trans (.k_rule _ _)

theorem seriesHalts (M : TM n a) (xs : List Bool) :
    question (indexOf M xs) ↔ ∃ b, Runs M xs b := by
  refine (atSeries _).trans ((acceptsFrom (Halting.forgetBit M) xs (atConstant _)).trans ?_)
  exact ⟨fun h => Halting.back M h,fun ⟨_,h⟩ => Halting.forward h⟩

theorem rightLarge (f x : CL) : encode x < encode (f ⋄ x) := by
  have h := Diagonal.unpair_snd_lt (Diagonal.pair (encode f) (encode x))
  rw [Diagonal.unpair_pair] at h
  change encode x < Diagonal.pair (encode f) (encode x) + 1 at h
  rw [encode]
  omega

def filler : Nat → CL
  | 0 => .k
  | i+1 => .k ⋄ filler i

theorem largeFiller (i : Nat) : i ≤ encode (filler i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (rightLarge .k (filler i))

theorem largeConstant (i : Nat) (m : CL) : ∃ j, i < j ∧ Eqv (series j) m :=
  ⟨_,Nat.lt_trans (Nat.lt_of_le_of_lt (largeFiller i) (rightLarge (.k ⋄ m) _))
    (rightLarge .k _), (atConstant _).trans (.k_rule _ _)⟩

theorem bothUnbounded (i : Nat) :
    (∃ j, i < j ∧ question j) ∧ (∃ j, i < j ∧ ¬ question j) := by
  obtain ⟨j,l,y⟩ := largeConstant i (numeral 0)
  obtain ⟨k,u,z⟩ := largeConstant i (numeral 1)
  exact ⟨⟨j,l,(atSeries j).mpr (zero y)⟩,⟨k,u,fun h => one z ((atSeries k).mp h)⟩⟩

/-- All witnesses fixed before quantifying over machines and indices. -/
theorem fixedContexts :
    ∃ (C D : Row → Row) (E : Row), AnyOnce C ∧ Once OnlyT D ∧ OnlyT E ∧
      (∀ i, let d := C (copies D E i)
            hits fst d = 1 ∧ hits snd d = 8491657 + 19836*i ∧ hits thd d = 1) ∧
      (∀ {n a} (M : TM n a), (∀ i, Turing.Correct M [⟨3,C (copies D E i)⟩,K]) → False) :=
  ⟨envelope,block,seed,envelopeOnce,blockOnce,seedOnly,multiplicities,
    fun M => oneBlockUndecidable M⟩

end FrontierResearch.SingleArbitrary1215
