import FrontierResearch.Last1215Count

/-! The diagonal runs the putative algorithm on its actual binary
tape. It uses only the promised family. It also applies to the iteration
index, or to the multiplicity given as a unary string. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open SingleArbitrary1215 (series tally universal selfInput atConstant indexOf largeConstant)
open Turing (TM Runs Correct)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

open Bracket
open SingleArbitrary1215 (ones FromIndex affineTape)
open Diagonal (clB cl_b Eqv)
open Turing (driver result computes)

def Answers (M : TM n a) (xs : List Bool) (i : Nat) :=
  ∃ b, Runs M xs b ∧ (b = true ↔ question i)

theorem impossibleIndex (M : TM n a) {bits : Nat → List Bool} (print : FromIndex M bits)
    (ok : ∀ i, Answers M (bits i) i) : False := by
  obtain ⟨w,hw⟩ := print
  let d := clB ⋄ driver M ⋄ w
  let i := Diagonal.encode d
  obtain ⟨b,h,v⟩ := ok i
  have q : Eqv (series i) (result b) :=
    (((selfInput d).trans (cl_b _ _ _)).trans (.ap (.refl _) (hw i))).trans (computes h)
  cases b with
  | false => exact Bool.false_ne_true (v.mpr ((correct i).mpr (zero q)))
  | true => exact one q ((correct i).mp (v.mp rfl))

theorem seriesUndecidable (M : TM n a)
    (ok : ∀ i, Correct M (family i)) : False :=
  impossibleIndex M (familyTape M) ok

theorem undecidable (M : TM n a)
    (ok : ∀ d : Body 3, hits fst d = 1 → hits snd d = 1 → 2 ≤ hits thd d →
      Correct M [⟨3,d⟩,K]) : False :=
  seriesUndecidable M (fun i => ok (rowAt i)
    (promised _ _).1 (promised _ _).2.1 (promised _ _).2.2)

theorem unaryUndecidable (M : TM n a) (ok : ∀ i, Answers M (ones i) i) : False := by
  apply impossibleIndex M (affineTape M 0 1)
  simpa using ok

theorem countUndecidable (M : TM n a)
    (ok : ∀ i, Answers M (ones (hits thd (rowAt i))) i) : False := by
  apply impossibleIndex M (affineTape M 14990649 35033)
  intro i
  rw [← sizeFamily]
  exact ok _

theorem emptyIncomplete : ¬ question 0 := by
  intro complete
  have e : Eqv (series 0) (.ap .k .k) := selfInput .k
  have v := (same e).mp ((correct 0).mp complete)
  cases v with
  | push t =>
    cases t with
    | take p => cases p

theorem exampleComplete : question 42 := by
  have e : Diagonal.encode (.ap .k (Diagonal.numeral 0)) = 42 := rfl
  rw [← e]
  exact (correct _).mpr (zero (atConstant _))

theorem exampleCount : hits thd (rowAt 42) = 16462035 := sizeFamily _

end FrontierResearch.Last1215
