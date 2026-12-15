import FrontierResearch.First1215Decision
import FrontierResearch.SingleArbitrary1215Index

/-! No decision machine even on the single sequence of bodies. -/
namespace FrontierResearch.First1215
open Diagonal Bracket Bracket.E

open Turing (TM Correct Runs result computes)
open Quotation (tree node Good constant)
open Binary (tape inputBits write_bits)

open SingleArbitrary1215 (quoteSeries quoteLawSeries tally FromIndex series selfInput)

theorem seriesTape (M : TM n a) :
    FromIndex M (fun i => inputBits (input (series i))) := by
  let p := Turing.digitCode M
  have tapeOf : Good (fun m => tape p .k (inputBits (input m))) := by
    obtain ⟨d,hd⟩ := Good.ap (writer p) (constant .k)
    exact ⟨d,fun m => (hd m).trans (write_bits _ _ .k)⟩
  obtain ⟨d,hd⟩ := tapeOf
  exact ⟨clB ⋄ d ⋄ quoteSeries, fun i =>
    ((cl_b _ _ _).trans (.ap (.refl _) (quoteLawSeries i))).trans (hd (series i))⟩

/-- The diagonal needs correctness only for indices of the form encode d. -/
theorem impossibleIndex (M : TM n a) {bits : Nat → List Bool} (print : FromIndex M bits)
    (ok : ∀ d, ∃ b, Runs M (bits (encode d)) b ∧
       (b = true ↔ Complete (input (series (encode d))))) : False := by
  obtain ⟨w,hw⟩ := print
  let d := clB ⋄ Turing.driver M ⋄ w
  let i := encode d
  obtain ⟨b,h,v⟩ := ok d
  have q : Eqv (series i) (result b) :=
    (((selfInput d).trans (cl_b _ _ _)).trans (.ap (.refl _) (hw i))).trans (computes h)
  cases b with
  | false => exact Bool.false_ne_true (v.mpr (zero q))
  | true => exact one q (v.mp rfl)

theorem seriesUndecidable (M : TM n a)
    (ok : ∀ i, Correct M (input (series i))) : False :=
  impossibleIndex M (seriesTape M) (fun d => ok (encode d))

end FrontierResearch.First1215
