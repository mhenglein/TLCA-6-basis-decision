import FrontierResearch.SingleArbitrary1215Identity
import FrontierResearch.SingleArbitrary1215Examples

/-! The target can be fixed to the closed identity. This is a statement
about beta-conversion of the tree itself, before supplying any operand. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open Turing (TM Runs)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

def hasIdentity (i : Nat) := Represents [⟨3,rowAt i⟩,K] idTerm

theorem identityAt (i : Nat) : hasIdentity i ↔ question i := by
  unfold hasIdentity question rowAt
  rw [exactFamily]
  exact identityIff _

theorem identityHalts (M : TM n a) (xs : List Bool) :
    hasIdentity (indexOf M xs) ↔ ∃ b, Runs M xs b :=
  (identityAt _).trans (seriesHalts M xs)

theorem identityExamples : ¬ hasIdentity 0 ∧ hasIdentity 42 :=
  ⟨fun h => emptyIncomplete ((identityAt 0).mp h), (identityAt 42).mpr exampleComplete⟩

def CorrectIdentity (M : TM n a) (B : List Rule) :=
  ∃ b, Runs M (Binary.inputBits B) b ∧ (b = true ↔ Represents B idTerm)

theorem identityFamilyUndecidable (M : TM n a)
    (ok : ∀ i, CorrectIdentity M [⟨3,rowAt i⟩,K]) : False := by
  apply oneBlockUndecidable M
  intro i
  obtain ⟨b,run,eq⟩ := ok i
  exact ⟨b,run,eq.trans (identityAt i)⟩

theorem identityUndecidable (M : TM n a)
    (ok : ∀ d : Body 3, hits fst d = 1 → hits thd d = 1 → 2 ≤ hits snd d →
      CorrectIdentity M [⟨3,d⟩,K]) : False := by
  apply identityFamilyUndecidable M
  intro i
  have h : promise (rowAt i) := by
    unfold rowAt
    rw [exactFamily]
    exact promised _
  exact ok _ h.1 h.2.1 h.2.2

theorem identityForTwoSingletons (M : TM n a)
    (ok : ∀ d : Body 3, twoSingletons d → CorrectIdentity M [⟨3,d⟩,K]) : False :=
  identityUndecidable M (fun d h v _ => ok d ⟨fst,thd,by decide,h,v⟩)

theorem identityCountUndecidable (M : TM n a)
    (ok : ∀ i, ∃ b, Runs M (ones (hits snd (rowAt i))) b ∧
       (b = true ↔ hasIdentity i)) : False := by
  apply multiplicityUndecidable M
  intro i
  obtain ⟨b,run,h⟩ := ok i
  unfold rowAt at run
  rw [exactFamily] at run
  exact ⟨b,run,h.trans ((identityAt i).trans (atSeries i))⟩

end FrontierResearch.SingleArbitrary1215
