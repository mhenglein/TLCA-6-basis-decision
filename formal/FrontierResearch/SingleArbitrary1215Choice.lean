import FrontierResearch.SingleArbitrary1215Beta

/-! Five projections as directed steps. The last, unused operand lets
the final selector both choose its branch and discard one argument. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

def options5 (s a b c d e : T n) :=
  [pad T.ap s 4 a, pad T.ap (s ⬝ s) 3 b, pad T.ap (s ⬝ s ⬝ s) 2 c,
    s ⬝ s ⬝ s ⬝ s ⬝ d, e, s]

theorem optionEq (s a b c d e : T n) :
    choice T.ap s a b c d e = feed s (options5 s a b c d e) := rfl

theorem branch0 (a b c d e : T n) : Steps (choice T.ap (tw 0) a b c d e) a := by
  let args := (options5 k a b c d e).drop 2
  exact (fill (dropK (pad T.ap k 4 a) (pad T.ap (k ⬝ k) 3 b)) args).trans
    (removePad args a)

theorem branch1 (a b c d e : T n) : Steps (choice T.ap (tw 1) a b c d e) b := by
  let s : T n := tw 1
  let args := (options5 s a b c d e).drop 3
  have p := (betaMap n).pad (dropK k s) 3 (.refl b)
  have l := ((dropK k (pad T.ap s 4 a)).app p).app
    (.refl (pad T.ap (s ⬝ s ⬝ s) 2 c))
  exact (fill (l.trans (dropK _ _)) args).trans (removePad args b)

theorem branch2 (a b c d e : T n) : Steps (choice T.ap (tw 2) a b c d e) c := by
  let s : T n := tw 2
  let args := [e,s]
  have p := (betaMap n).pad (reduceTag [s,s] 0) 2 (.refl c)
  have l := ((reduceTag [pad T.ap s 4 a,pad T.ap (s ⬝ s) 3 b] 0).app p).app
    (.refl (s ⬝ s ⬝ s ⬝ s ⬝ d))
  exact (fill (l.trans (dropK _ _)) args).trans (removePad args c)

theorem branch3 (a b c d e : T n) : Steps (choice T.ap (tw 3) a b c d e) d := by
  let s : T n := tw 3
  have l := ((reduceTag ((options5 s a b c d e).take 3) 0).app
    ((reduceTag [s,s,s] 0).app (.refl d))).app (.refl e)
  exact ((l.trans (dropK _ _)).app (.refl s)).trans (dropK _ _)

theorem branch4 (a b c d e : T n) : Steps (choice T.ap (tw 4) a b c d e) e := by
  let s : T n := tw 4
  exact (fill (reduceTag ((options5 s a b c d e).take 4) 0) [e,s]).trans (dropK _ _)

end FrontierResearch.SingleArbitrary1215
