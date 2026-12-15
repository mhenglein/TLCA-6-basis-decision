import FrontierResearch.SingleArbitrary1215Single

/-! The second record exposes both fields and one instruction using only
the first record, with no recursion through the equation being proved. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

abbrev record2 (g a b : T n) := pair T.ap k g a b

theorem keyR (h : Acts m g) (b : T n) : Steps (key T.ap (record1 g b)) k := by
  let r := record1 g b
  have first := toSteps (singleAction h b r)
  have inner := fill (toSteps (singleAction h b (tw 8))) [spare,b,tw 3]
  have after := reduceTag [tw 8,spare,b,tw 3,spare,b,tw 3] 1
  exact ((first.trans (inner.trans after)).app (.refl r)).trans (dropK k r)

theorem getR (h : Acts m g) (b : T n) : Steps (get T.ap k (record1 g b)) k := by
  have pick := (toSteps (singleAction h b (tw 7))).trans
    (reduceTag [tw 8,spare,b,tw 3] 3)
  have e := (fill pick [k,k,k]).trans (reduceTag [k,k,k] 0)
  exact (fill e [tw 3,k,k,k,k]).trans <|
    (fill (dropK (tw 3) k) [k,k,k]).trans (reduceTag [k,k,k] 0)

theorem dummyR (h : Acts m g) (b : T n) :
    Steps (dummy T.ap k (record1 g b)) (tw 18) := by
  have pick := (toSteps (singleAction h b (tw 4))).trans
    (reduceTag [tw 8,spare,b,tw 3] 0)
  have e := (fill pick [k,k,k,k]).trans ((fill (dropK k k) [k,k]).trans (dropK k k))
  exact ((betaMap n).select e (.refl (tw 18)) (.refl (tw 8))).trans (selectFirst _ _)

theorem fieldR (h : Acts m g) (b : T n) : Steps (field T.ap (record1 g b)) b :=
  ((Steps.refl _).app ((betaMap n).tag (keyR h b) 2)).trans <|
    (toSteps (singleAction h b (tw 2))).trans <|
      (fill (reduceTag [tw 8,spare] 0) [b,tw 3]).trans (dropK _ _)

theorem instrR (h : Acts m g) (b : T n) :
    Steps (instruction T.ap (record1 g b)) (k ⬝ execute T.ap k b) :=
  (keyR h b).app ((betaMap n).execute (keyR h b) (fieldR h b))

def fields (g a b : T n) := [tw 18,tw 8,spare,b,tw 3,record1 g b,k ⬝ execute T.ap k b,a,b]

theorem pairAction (h : Acts m g) (a b x : T n) :
    Strict (record2 g a b ⬝ x) (feed x (fields g a b)) := by
  let r := record1 g b
  refine HaltCost.extend (h a r x) ?_
  have frontEq := frontReduce m x (keyR h b) (getR h b) (dummyR h b)
  have l := ((Steps.refl r).app frontEq).trans (toSteps (singleAction h b (x ⬝ tw 18)))
  exact (((l.app (.refl r)).app (instrR h b)).app (.refl a)).app (fieldR h b)

theorem readA (h : Acts m g) (a b : T n) :
    Strict (first T.ap k (record2 g a b)) a := by
  refine HaltCost.extend (pairAction h a b (tw 7)) ?_
  exact (fill (reduceTag [tw 18,tw 8,spare,b,tw 3,record1 g b,k ⬝ execute T.ap k b] 0)
    [a,b]).trans (dropK _ _)

theorem readB (h : Acts m g) (a b : T n) :
    Steps (second T.ap k (record2 g a b)) b := by
  have sel := reduceTag [tw 18,tw 8,spare,b,tw 3,record1 g b,k ⬝ execute T.ap k b,a] 0
  exact ((toSteps (pairAction h a b (tw 8))).app (.refl k)).trans <|
    (fill sel [b,k]).trans (dropK _ _)

theorem runField (h : Acts m g) (a b : T n) :
    Strict (record2 g a b ⬝ tw 6) (execute T.ap k b) := by
  refine HaltCost.extend (pairAction h a b (tw 6)) ?_
  let d := execute T.ap k b
  exact (fill (reduceTag [tw 18,tw 8,spare,b,tw 3,record1 g b] 0) [k ⬝ d,a,b]).trans
    ((fill (dropK (k ⬝ d) a) [b]).trans (dropK _ _))

end FrontierResearch.SingleArbitrary1215
