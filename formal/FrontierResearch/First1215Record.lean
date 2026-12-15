import FrontierResearch.First1215Single

/-! The second record exposes both fields and one instruction using only
the first record, with no recursion through the equation being proved. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

theorem keyR (h : Acts m g) (b : T n) :
    Steps (key T.ap (record1 g b)) k := keyOf (singleAction h b)

theorem getR (h : Acts m g) (b : T n) : Steps (get T.ap k (record1 g b)) k :=
  (fill (nextOf (singleAction h b)) [tw 6,k,k,k,k,k,k,k]).trans
    (reduceTag [k,k,k,k,k,k,k] 0)

theorem fieldR (h : Acts m g) (b : T n) :
    Steps (field T.ap (record1 g b)) b :=
  ((betaMap n).first (keyR h b) (.refl _)).trans (toSteps (leftOf (singleAction h b)))

def fields (m : CL) (g a b : T n) := tw 18 :: slots m (record1 g b) a

theorem pairAction (h : Acts m g) (a b x : T n) :
    Strict (record2 g a b ⬝ x) (feed x (fields m g a b)) :=
  makeAction h (record1 g b) a x (keyR h b) (getR h b)

theorem readA (h : Acts m g) (a b : T n) :
    Strict (first T.ap k (record2 g a b)) a :=
  leftOf (m := m) (a := a) (t := record1 g b) (pairAction h a b)

theorem lastField (h : Acts m g) (a b x : T n) :
    Steps (record2 g a b ⬝ pad T.ap k 8 x) (x ⬝ b) := by
  let xs := (fields m g a b).take 8
  exact (toSteps (pairAction h a b (pad T.ap k 8 x))).trans
    ((removePad xs x).app (fieldR h b))

theorem readB (h : Acts m g) (a b : T n) :
    Steps (second T.ap k (record2 g a b)) b :=
  ((lastField h a b k).app (.refl k)).trans (dropK b k)

theorem keyP (h : Acts m g) (a b : T n) :
    Steps (key T.ap (record2 g a b)) k :=
  keyOf (m := m) (a := a) (t := record1 g b) (pairAction h a b)

/-- The fourth slot is a single K wrapper. The sixth consumes it. -/
theorem runField (h : Acts m g) (a b : T n) :
    let t := record2 g a b
    Strict (g ⬝ t ⬝ tw 3 ⬝ k) (execute T.ap k t) := by
  let t := record2 g a b
  refine HaltCost.extend (h t (tw 3) k) ?_
  have v := keyP h a b
  have j := v.app ((betaMap n).execute v (.refl t))
  have pick := fill (reduceTag [t,t,front T.ap m t k] 0) [instruction T.ap t,t,field T.ap t]
  exact pick.trans (((dropK _ t).trans j).app (.refl (field T.ap t)) |>.trans (dropK _ _))

end FrontierResearch.First1215
