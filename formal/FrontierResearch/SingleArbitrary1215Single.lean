import FrontierResearch.SingleArbitrary1215Beta

/-! The first record. Neither record assumes a successful machine test. -/
namespace FrontierResearch.SingleArbitrary1215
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
    exact ((dropK _ (tw 3)).app (.refl k)).trans
      (((back.trans (ih (k ⬝ x))).app (.refl k)).trans (dropK _ _))

theorem frontReduce (m : CL) (x : T n)
    (v : Steps (key T.ap t) k) (w : Steps (get T.ap k t) k)
    (y : Steps (dummy T.ap k t) d) : Steps (front T.ap m t x) (x ⬝ d) := by
  have gw := ((betaMap n).get v (.refl t)).trans w
  have dv := ((betaMap n).dummy v (.refl t)).trans y
  have pv := ((betaMap n).program v gw m).trans (pickK _ k)
  have iu := (betaMap n).inner v gw dv pv (.refl x)
  have inn : Steps (inner T.ap k k d k x) (x ⬝ d) :=
    (dropK _ k).trans ((((dropK _ (tw 3)).trans (dropK x k))).app (.refl d))
  have r := betaMap n
  have mid := r.middle v gw (.refl t) (iu.trans inn)
  refine mid.trans ?_
  let z := second T.ap k t
  have top := r.ap (pickK (first T.ap k z) k)
    (r.ap (pickK (second T.ap k z) k) (.refl (x ⬝ d)))
  exact (r.repeatUse (.refl k) (.refl k) 15 (r.pad (.refl k) 13 top)).trans
    (peelK 15 (x ⬝ d))

theorem keyK : Steps (key T.ap (k : T n)) k := dropK k k

theorem getK : Steps (get T.ap k (k : T n)) k :=
  reduceTag [k,k,k,tw 3,k,k,k,k] 0

theorem dummyK : Steps (dummy T.ap k (k : T n)) (tw 8) :=
  ((betaMap n).select (reduceTag [k,k,k,k] 1) (.refl (tw 18)) (.refl (tw 8))).trans
    (selectLast _ _)

theorem fieldK : Steps (field T.ap (k : T n)) (tw 3) :=
  (Steps.refl k).app ((betaMap n).tag keyK 2)

abbrev record1 (g b : T n) := single T.ap k g b
abbrev spare : T n := instruction T.ap k

theorem singleAction (h : Acts m g) (b x : T n) :
    Strict (record1 g b ⬝ x) (x ⬝ tw 8 ⬝ spare ⬝ b ⬝ tw 3) := by
  refine HaltCost.extend (h b k x) ?_
  exact ((fill (dropK _ k) [spare,b,field T.ap k]).trans
    ((((frontReduce m x keyK getK dummyK).app (.refl spare)).app (.refl b)).app fieldK))

end FrontierResearch.SingleArbitrary1215
