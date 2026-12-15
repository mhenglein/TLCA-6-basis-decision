import FrontierResearch.SingleArbitrary1215Decision
import FrontierResearch.SingleArbitrary1215Decode

/-! No decision machine even on the single sequence of bodies. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal Bracket Bracket.E

open Turing (TM Correct Runs result computes)
open Quotation (tree node Good constant)
open Binary (tape inputBits write_bits)

def quoteStep : E 2 := lit node ⊚ lit (tree Turing.next) ⊚ (v 1 ⊚ v 0)
def quoteBody : E 2 := v 0 ⊚ lit (tree .k) ⊚ (lit (fn2 quoteStep) ⊚ v 1)
def quoteTally := Turing.fix (fn2 quoteBody)

theorem quoteLaw (x : CL) :
    Eqv (quoteTally ⋄ x) (x ⋄ tree .k ⋄ (fn2 quoteStep ⋄ quoteTally)) :=
  ((Turing.unfold_fix (fn2 quoteBody)).app_right x).trans (beta2 quoteBody quoteTally x)

theorem quoteIndex (i : Nat) : Eqv (quoteTally ⋄ tally i) (tree (tally i)) := by
  induction i with
  | zero => exact (quoteLaw _).trans (.k_rule _ _)
  | succ i ih =>
    have p : Eqv (fn2 quoteStep ⋄ quoteTally ⋄ tally i)
        (node ⋄ tree Turing.next ⋄ (quoteTally ⋄ tally i)) :=
      beta2 quoteStep quoteTally (tally i)
    exact (((quoteLaw _).trans (tallySucc i _ _)).trans p).trans (.ap (.refl _) ih)

def quoteSeries := clB ⋄ (node ⋄ tree universal) ⋄ quoteTally
theorem quoteLawSeries (i : Nat) :
    Eqv (quoteSeries ⋄ tally i) (tree (series i)) :=
  (cl_b _ _ _).trans (.ap (.refl _) (quoteIndex i))

/-- Codes printed on arbitrary tape alphabets, from the index alone. -/
def FromIndex (M : TM n a) (bits : Nat → List Bool) : Prop :=
  ∃ d, ∀ i, Eqv (d ⋄ tally i) (tape (Turing.digitCode M) .k (bits i))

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

end FrontierResearch.SingleArbitrary1215
