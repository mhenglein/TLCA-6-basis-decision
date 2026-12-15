import FrontierResearch.First1215Translate

/-! When the test succeeds one packet provides both inputs for open
composition. Exchange will use the final field of another packet. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

open Cancel (steps_conv)

def packet (g a b : T n) := record2 g (record2 g a b) (pad T.ap k 7 g)

theorem getPacket (h : Acts m g) (a b : T n) :
    Steps (get T.ap k (packet g a b)) g := by
  let arg := pad T.ap k 7 g
  let r := record1 g arg
  let xs : List (T n) := [k,k,k,k,k,k,k]
  have next := nextOf (m := m) (a := record2 g a b) (t := r)
    (pairAction h (record2 g a b) arg)
  have pick := (next.app (.refl (tw 6))).trans (toSteps (leftOf (singleAction h arg)))
  exact (fill pick xs).trans (removePad xs g)

theorem useKeep (h : Acts m g) (i : Nat) (y : T n) :
    Steps (repeatUse T.ap k g i y) y := by
  induction i with
  | zero => exact .refl _
  | succ _ ih => exact (useU h _ _).trans ih

theorem testKeep (h : Acts m g) (e : Conv (test T.ap k g m) k) (x d : T n) :
    Conv (inner T.ap k g d (program T.ap k g m) x) x := by
  have p := (steps_conv (pickU h (test T.ap k g m) k)).trans e
  have v := (convMap n).inner (.refl k) (.refl g) (.refl d) p (.refl x)
  exact v.trans ((k_two _ g).trans ((steps_conv (useU h _ d)).trans (k_two x k)))

theorem midKeep (h : Acts m g) (a b x : T n) :
    Steps (middle T.ap k g (packet g a b) x) (pad T.ap k 2 (a ⬝ (b ⬝ x))) := by
  let r := betaMap n
  have q := toSteps (readA h (record2 g a b) (pad T.ap k 7 g))
  have l := (pickU h _ k).trans ((r.first (.refl k) q).trans (toSteps (readA h a b)))
  have u := (pickU h _ k).trans ((r.second (.refl k) q).trans (readB h a b))
  exact (useKeep h 4 _).trans (r.pad (.refl k) 2 (l.app (u.app (.refl x))))

theorem frontKeep (h : Acts m g) (e : Conv (test T.ap k g m) k) (a b x : T n) :
    Conv (front T.ap m (packet g a b) x) (pad T.ap k 2 (a ⬝ (b ⬝ x))) := by
  let r := betaMap n
  have y := keyP h (record2 g a b) (pad T.ap k 7 g)
  have w := (r.get y (.refl _)).trans (getPacket h a b)
  have v := r.inner y w (r.tag y 18) (r.program y w m) (.refl x)
  have l := (steps_conv v).trans (testKeep h e _ _)
  exact ((convMap n).middle (steps_conv y) (steps_conv w) (.refl (packet g a b)) l).trans
    (steps_conv (midKeep h a b x))

def compose (g a b : T n) := g ⬝ packet g a b ⬝ tw 2

theorem composeLaw (h : Acts m g) (e : Conv (test T.ap k g m) k) (a b x : T n) :
    Conv (compose g a b ⬝ x) (a ⬝ (b ⬝ x)) := by
  let q := packet g a b
  let y := a ⬝ (b ⬝ x)
  let v := front T.ap m q x
  let j := instruction T.ap q
  have read := fill (reduceTag [q,q] 0) [v,j,q,field T.ap q]
  have v₀ := read.trans (fill (dropK v j) [q,field T.ap q])
  have v₁ := Conv.ap (Conv.ap (frontKeep h e a b x) (.refl q)) (.refl (field T.ap q))
  exact (steps_conv ((toSteps (h q (tw 2) x)).trans v₀)).trans
    (v₁.trans (steps_conv (removePad [q,field T.ap q] y)))

end FrontierResearch.First1215
