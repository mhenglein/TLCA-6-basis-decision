import FrontierResearch.Turing

/-! Count with a single iterated SK operation. The half function passes
the quotient to one of its two continuations according to parity. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal Bracket Bracket.E

/-- Scott numerals, distinct from the two output numerals. -/
def tally : Nat → CL
  | 0 => .k
  | n+1 => Turing.next ⋄ tally n

theorem tallySucc (n : Nat) (x y : CL) :
    Eqv (tally (n+1) ⋄ x ⋄ y) (y ⋄ tally n) :=
  beta3 (v 0 ⊚ v 2) (tally n) x y

def skipTwo : E 4 :=
  v 3 ⊚ v 0 ⊚ (lit clB ⊚ v 2 ⊚ lit Turing.next) ⊚ (lit clB ⊚ v 1 ⊚ lit Turing.next)
def skipOne : E 4 :=
  v 0 ⊚ (v 1 ⊚ lit .k) ⊚ (lit (fn4 skipTwo) ⊚ v 3 ⊚ v 2 ⊚ v 1)
def halveBody : E 4 :=
  v 2 ⊚ (v 1 ⊚ lit .k) ⊚ (lit (fn4 skipOne) ⊚ v 3 ⊚ v 1 ⊚ v 0)
def halve := Turing.fix (fn4 halveBody)

theorem halveLaw (x e o : CL) :
    Eqv (halve ⋄ x ⋄ e ⋄ o) (x ⋄ (e ⋄ .k) ⋄ (fn4 skipOne ⋄ halve ⋄ e ⋄ o)) :=
  ((Turing.unfold_fix (fn4 halveBody)).app3 x e o).trans (beta4 halveBody halve x e o)

theorem halveOne (n : Nat) (e o : CL) :
    Eqv (halve ⋄ tally (n+1) ⋄ e ⋄ o)
      (tally n ⋄ (o ⋄ .k) ⋄ (fn4 skipTwo ⋄ halve ⋄ e ⋄ o)) :=
  ((halveLaw _ _ _).trans (tallySucc n _ _)).trans (beta4 skipOne halve e o (tally n))

theorem halveTwo (n : Nat) (e o : CL) :
    Eqv (halve ⋄ tally (n+2) ⋄ e ⋄ o)
      (halve ⋄ tally n ⋄ (clB ⋄ e ⋄ Turing.next) ⋄ (clB ⋄ o ⋄ Turing.next)) :=
  ((halveOne (n+1) _ _).trans (tallySucc n _ _)).trans (beta4 skipTwo halve e o (tally n))

theorem halveEven (n : Nat) (e o : CL) :
    Eqv (halve ⋄ tally (2*n) ⋄ e ⋄ o) (e ⋄ tally n) := by
  induction n generalizing e o with
  | zero => exact (halveLaw _ _ _).trans (.k_rule _ _)
  | succ n ih =>
    rw [Nat.mul_succ]
    exact ((halveTwo _ _ _).trans (ih _ _)).trans (cl_b _ _ _)

theorem halveOdd (n : Nat) (e o : CL) :
    Eqv (halve ⋄ tally (2*n+1) ⋄ e ⋄ o) (o ⋄ tally n) := by
  induction n generalizing e o with
  | zero => exact (halveOne 0 _ _).trans (.k_rule _ _)
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega]
    exact ((halveTwo _ _ _).trans (ih _ _)).trans (cl_b _ _ _)

end FrontierResearch.SingleArbitrary1215
