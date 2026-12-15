import FrontierResearch.SingleArbitrary1215Half

/-! A single SK decoder for all finite source trees. Only the equations
on actual codes are used. Nothing about an arbitrary decoded value is
inferred from its behavior after application. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal Bracket Bracket.E

def incFirst : E 3 := v 2 ⊚ (lit Turing.next ⊚ v 1) ⊚ v 0
def onOdd : E 3 := v 2 ⊚ v 0 ⊚ (lit (fn3 incFirst) ⊚ v 1)
def splitBody : E 3 :=
  lit halve ⊚ v 1 ⊚ (v 0 ⊚ lit .k) ⊚ (lit (fn3 onOdd) ⊚ v 2 ⊚ v 0)
def splitCode := Turing.fix (fn3 splitBody)

theorem splitLaw (x c : CL) :
    Eqv (splitCode ⋄ x ⋄ c)
      (halve ⋄ x ⋄ (c ⋄ .k) ⋄ (fn3 onOdd ⋄ splitCode ⋄ c)) :=
  ((Turing.unfold_fix (fn3 splitBody)).app2 x c).trans (beta3 splitBody splitCode x c)

theorem onPair (i j : Nat) (c : CL) :
    Eqv (splitCode ⋄ tally (Diagonal.pair i j) ⋄ c) (c ⋄ tally i ⋄ tally j) := by
  induction i generalizing c with
  | zero => exact (splitLaw _ c).trans (halveEven j _ _)
  | succ i ih =>
    let p := tally (Diagonal.pair i j)
    have h := (splitLaw _ c).trans (halveOdd (Diagonal.pair i j) _ _)
    have v : Eqv (fn3 onOdd ⋄ splitCode ⋄ c ⋄ p)
        (splitCode ⋄ p ⋄ (fn3 incFirst ⋄ c)) := beta3 onOdd splitCode c p
    exact (((h.trans v).trans (ih _))).trans (beta3 incFirst c (tally i) (tally j))

def readBoth : E 3 := v 2 ⊚ v 1 ⊚ (v 2 ⊚ v 0)
def readPair : E 2 := lit splitCode ⊚ v 0 ⊚ (lit (fn3 readBoth) ⊚ v 1)
def afterK : E 2 := v 0 ⊚ lit .s ⊚ (lit (fn2 readPair) ⊚ v 1)
def decodeBody : E 2 := v 0 ⊚ lit .k ⊚ (lit (fn2 afterK) ⊚ v 1)
def decoder := Turing.fix (fn2 decodeBody)

theorem decodeLaw (x : CL) :
    Eqv (decoder ⋄ x) (x ⋄ .k ⋄ (fn2 afterK ⋄ decoder)) :=
  ((Turing.unfold_fix (fn2 decodeBody)).app_right x).trans (beta2 decodeBody decoder x)

theorem decodeSucc (n : Nat) :
    Eqv (decoder ⋄ tally (n+1)) (tally n ⋄ .s ⋄ (fn2 readPair ⋄ decoder)) :=
  ((decodeLaw _).trans (tallySucc n _ _)).trans (beta2 afterK decoder (tally n))

theorem decodePair (i j : Nat) :
    Eqv (decoder ⋄ tally (2 + Diagonal.pair i j))
      (decoder ⋄ tally i ⋄ (decoder ⋄ tally j)) := by
  let n := Diagonal.pair i j
  rw [Nat.add_comm]
  have h := (decodeSucc (n+1)).trans (tallySucc n _ _)
  have v : Eqv (fn2 readPair ⋄ decoder ⋄ tally n)
      (splitCode ⋄ tally n ⋄ (fn3 readBoth ⋄ decoder)) := beta2 readPair decoder (tally n)
  exact ((h.trans v).trans (onPair i j _)).trans (beta3 readBoth decoder (tally i) (tally j))

theorem readSource (m : CL) : Eqv (decoder ⋄ tally (encode m)) m := by
  induction m with
  | k => exact (decodeLaw _).trans (.k_rule _ _)
  | s => exact (decodeSucc 0).trans (.k_rule _ _)
  | ap f x hf hx => exact (decodePair _ _).trans (.ap hf hx)

def universal := fn1 (lit decoder ⊚ v 0 ⊚ v 0)
def series (n : Nat) := universal ⋄ tally n

theorem selfInput (m : CL) : Eqv (series (encode m)) (m ⋄ tally (encode m)) :=
  (beta1 (lit decoder ⊚ v 0 ⊚ v 0) (tally (encode m))).trans ((readSource m).app_right _)

end FrontierResearch.SingleArbitrary1215
