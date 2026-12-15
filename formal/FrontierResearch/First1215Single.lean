import FrontierResearch.First1215Beta

/-! The first record. Neither record assumes a successful machine test. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

theorem peelK (i : Nat) (x : T n) :
    Steps (repeatUse T.ap k k i (pad T.ap k i x)) x := by
  induction i generalizing x with
  | zero => exact .refl _
  | succ i ih =>
    have back := ((betaMap n).repeatUse (.refl k) (.refl k) i
      (a := pad T.ap k (i+1) x) (A := pad T.ap k i (k ⬝ x))
      (by
        clear ih
        induction i with
        | zero => exact .refl _
        | succ _ ih => exact (Steps.refl k).app ih))
    exact ((dropK _ (tw 4)).app (.refl k)).trans
      (((back.trans (ih (k ⬝ x))).app (.refl k)).trans (dropK _ _))

theorem frontReduce (m : CL) (x : T n)
    (v : Steps (key T.ap t) k) (w : Steps (get T.ap k t) k) :
    Steps (front T.ap m t x) (x ⬝ tw 18) := by
  have gw := ((betaMap n).get v (.refl t)).trans w
  have dv := (betaMap n).tag v 18
  have pv := ((betaMap n).program v gw m).trans (pickK _ k)
  have iu := (betaMap n).inner v gw dv pv (.refl x)
  have inn : Steps (inner T.ap k k (tw 18) k x) (x ⬝ tw 18) :=
    (dropK _ k).trans ((((dropK _ (tw 4)).trans (dropK x k))).app (.refl (tw 18)))
  have r := betaMap n
  have mid := r.middle v gw (.refl t) (iu.trans inn)
  refine mid.trans ?_
  let z := first T.ap k t
  have top := r.ap (pickK (first T.ap k z) k)
    (r.ap (pickK (second T.ap k z) k) (.refl (x ⬝ tw 18)))
  exact (r.repeatUse (.refl k) (.refl k) 4 (r.pad (.refl k) 2 top)).trans
    (peelK 4 (x ⬝ tw 18))

theorem keyK : Steps (key T.ap (k : T n)) k := dropK k k

theorem getK : Steps (get T.ap k (k : T n)) k :=
  (fill (dropK (tw 7) (tw 6)) [k,k,k,k,k,k,k]).trans (reduceTag [k,k,k,k,k,k,k] 0)

abbrev record1 (g b : T n) := single T.ap k g b
abbrev record2 (g a b : T n) := pair T.ap k g a b

def slots (m : CL) (t a : T n) :=
  let d := pad T.ap k 2 a
  [d,d,front T.ap m d (instruction T.ap t),instruction T.ap d,d,field T.ap d,t,field T.ap t]

/-- Both records have the same nine positions. No claim about the two
unused calculations in the middle is needed. -/
theorem makeAction (h : Acts m g) (t a x : T n)
    (keyEq : Steps (key T.ap t) k) (getEq : Steps (get T.ap k t) k) :
    Strict (make T.ap k g t a ⬝ x) (feed x (tw 18 :: slots m t a)) := by
  let d := pad T.ap k 2 a
  let v := front T.ap m t x
  let j := instruction T.ap t
  let z := pad T.ap k 2 (g ⬝ d)
  refine HaltCost.extend (h t z x) ?_
  have first := fill (removePad [t,t] (g ⬝ d)) [v,j,t,field T.ap t]
  have next := fill (toSteps (h d v j)) [t,field T.ap t]
  exact first.trans (next.trans (fill (frontReduce m x keyEq getEq) (slots m t a)))

theorem singleAction (h : Acts m g) (b x : T n) :
    Strict (record1 g b ⬝ x) (feed x (tw 18 :: slots m k b)) :=
  makeAction h k b x keyK getK

/-- At any record, self-application exposes the fixed tag with 17 arguments. -/
theorem keyOf {t a z : T n}
    (act : ∀ x, Strict (z ⬝ x) (feed x (tw 18 :: slots m t a))) :
    Steps (key T.ap z) k := by
  let xs := slots m t a
  have v := fill (toSteps (act (tw 18))) xs
  have eq : Steps (feed (feed (tw 18) (tw 18 :: xs)) xs) (tw 1) :=
    reduceTag (tw 18 :: (xs ++ xs)) 1
  exact (((toSteps (act z)).trans (v.trans eq)).app (.refl z)).trans (dropK k z)

theorem fieldPad (a : T n) : Steps (field T.ap (pad T.ap k 2 a)) (k ⬝ a) :=
  dropK (k ⬝ a) _

theorem leftOf {t a z : T n}
    (act : ∀ x, Strict (z ⬝ x) (feed x (tw 18 :: slots m t a))) :
    Strict (first T.ap k z) a := by
  let d := pad T.ap k 2 a
  let xs := [tw 18,d,d,front T.ap m d (instruction T.ap t),instruction T.ap d,d]
  refine HaltCost.extend (act (tw 6)) ?_
  have pick := fill (reduceTag xs 0) [field T.ap d,t,field T.ap t]
  exact pick.trans (((dropK _ t).trans (fieldPad a)).app (.refl (field T.ap t)) |>.trans (dropK _ _))

theorem nextOf {t a z : T n}
    (act : ∀ x, Strict (z ⬝ x) (feed x (tw 18 :: slots m t a))) :
    Steps (z ⬝ tw 7) t := by
  let xs := (tw 18 :: slots m t a).take 7
  exact (toSteps (act (tw 7))).trans
    ((fill (reduceTag xs 0) [t,field T.ap t]).trans (dropK _ _))

end FrontierResearch.First1215
