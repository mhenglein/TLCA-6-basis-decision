import FrontierResearch.SingleArbitrary1215Count

/-! Even when the input supplies only the iteration index, or only the
actual multiplicity of the middle argument in unary, the answer for the
specified body is undecidable. This is not a test for arbitrary bodies
of the same size. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal Bracket Bracket.E

open Turing (TM Runs digitCode)
open Binary (tape)
open SinglePayload (hits)
open SingleFollow (snd)

def ones (n : Nat) := List.replicate n true
def dataTape (p : Bool → CL) (n : Nat) := tape p .k (ones n)
def prepend (p : Bool → CL) : Nat → CL
  | 0 => clI
  | m+1 => clB ⋄ p true ⋄ prepend p m

theorem moreOnes (p : Bool → CL) (m n : Nat) :
    Eqv (prepend p m ⋄ dataTape p n) (dataTape p (n+m)) := by
  induction m with
  | zero => exact cl_i _
  | succ m ih =>
    rw [← Nat.add_assoc]
    have h : dataTape p (n+m+1) = p true ⋄ dataTape p (n+m) := by
      unfold dataTape ones
      rw [List.replicate_succ]
      rfl
    rw [h]
    exact (cl_b _ _ _).trans (.ap (.refl _) ih)

def grow (u : CL) : E 2 := lit u ⊚ (v 1 ⊚ v 0)
def growBody (u z : CL) : E 2 := v 0 ⊚ lit z ⊚ (lit (fn2 (grow u)) ⊚ v 1)
def growBy (u z : CL) := Turing.fix (fn2 (growBody u z))

theorem growLaw (u z x : CL) :
    Eqv (growBy u z ⋄ x) (x ⋄ z ⋄ (fn2 (grow u) ⋄ growBy u z)) :=
  ((Turing.unfold_fix (fn2 (growBody u z))).app_right x).trans
    (beta2 (growBody u z) (growBy u z) x)

theorem affineTape (M : TM n a) (base stride : Nat) :
    FromIndex M (fun i => ones (base + stride*i)) := by
  let p := digitCode M
  let u := prepend p stride
  let z := dataTape p base
  let d := growBy u z
  refine ⟨d,fun i => ?_⟩
  change Eqv (d ⋄ tally i) (dataTape p (base + stride*i))
  induction i with
  | zero => exact (growLaw _ _ _).trans (.k_rule _ _)
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    have v : Eqv (fn2 (grow u) ⋄ d ⋄ tally i) (u ⋄ (d ⋄ tally i)) :=
      beta2 (grow u) d (tally i)
    exact ((((growLaw _ _ _).trans (tallySucc i _ _)).trans v).trans
      (.ap (.refl _) ih)).trans (moreOnes p stride (base + stride*i))

def Answers (M : TM n a) (xs : List Bool) (i : Nat) :=
  ∃ b, Runs M xs b ∧ (b = true ↔ Complete (input (series i)))

theorem unaryUndecidable (M : TM n a) (ok : ∀ i, Answers M (ones i) i) : False := by
  apply impossibleIndex M (affineTape M 0 1)
  intro d
  rw [Nat.one_mul,Nat.zero_add]
  exact ok _

theorem multiplicityUndecidable (M : TM n a)
    (ok : ∀ i, Answers M (ones (hits snd (body (series i)))) i) : False := by
  apply impossibleIndex M (affineTape M 8491657 19836)
  intro d
  have h := ok (encode d)
  rw [sizeFamily] at h
  exact h

end FrontierResearch.SingleArbitrary1215
