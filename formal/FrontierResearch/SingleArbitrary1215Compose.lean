import FrontierResearch.SingleArbitrary1215Translate

/-! When the test succeeds one packet provides both inputs for open
composition. Exchange will use the final field of another packet. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

open Cancel (steps_conv)

theorem keyP (h : Acts m g) (a b : T n) :
    Steps (key T.ap (record2 g a b)) k := by
  let z := record2 g a b
  let xs := [tw 8,spare,b,tw 3,record1 g b,k ⬝ execute T.ap k b,a,b]
  have first := toSteps (pairAction h a b z)
  have inner := fill (toSteps (pairAction h a b (tw 18))) xs
  have after := reduceTag (tw 18::(xs ++ xs)) 1
  exact ((first.trans (inner.trans after)).app (.refl z)).trans (dropK k z)

def packet (g a b : T n) := record2 g (pad T.ap k 8 g) (record2 g a b)

theorem getPacket (h : Acts m g) (a b : T n) :
    Steps (get T.ap k (packet g a b)) g := by
  let xs : List (T n) := [k,k,k,tw 3,k,k,k,k]
  exact (fill (toSteps (readA h (pad T.ap k 8 g) (record2 g a b))) xs).trans
    (removePad xs g)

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
    Steps (middle T.ap k g (packet g a b) x) (pad T.ap k 13 (a ⬝ (b ⬝ x))) := by
  let r := betaMap n
  have q := readB h (pad T.ap k 8 g) (record2 g a b)
  have l := (pickU h _ k).trans ((r.first (.refl k) q).trans (toSteps (readA h a b)))
  have u := (pickU h _ k).trans ((r.second (.refl k) q).trans (readB h a b))
  exact (useKeep h 15 _).trans (r.pad (.refl k) 13 (l.app (u.app (.refl x))))

theorem frontKeep (h : Acts m g) (e : Conv (test T.ap k g m) k) (a b x : T n) :
    Conv (front T.ap m (packet g a b) x) (pad T.ap k 13 (a ⬝ (b ⬝ x))) := by
  let r := betaMap n
  have y := keyP h (pad T.ap k 8 g) (record2 g a b)
  have w := (r.get y (.refl _)).trans (getPacket h a b)
  have v := r.inner y w (r.dummy y (.refl (packet g a b))) (r.program y w m) (.refl x)
  have l := (steps_conv v).trans (testKeep h e _ _)
  exact ((convMap n).middle (steps_conv y) (steps_conv w) (.refl (packet g a b)) l).trans
    (steps_conv (midKeep h a b x))

def compose (g a b : T n) := g ⬝ k ⬝ packet g a b

theorem composeLaw (h : Acts m g) (e : Conv (test T.ap k g m) k) (a b x : T n) :
    Conv (compose g a b ⬝ x) (a ⬝ (b ⬝ x)) := by
  let q := packet g a b
  let y := a ⬝ (b ⬝ x)
  let suffix := [q,instruction T.ap q,k,field T.ap q]
  have eq := (Conv.ap (.refl q) (frontKeep h e a b x))
  have keep := Conv.ap (Conv.ap (Conv.ap (Conv.ap eq (.refl q))
    (.refl (instruction T.ap q))) (.refl k)) (.refl (field T.ap q))
  have v := toSteps (pairAction h (pad T.ap k 8 g) (record2 g a b) (pad T.ap k 13 y))
  have u := removePad (fields g (pad T.ap k 8 g) (record2 g a b) ++ suffix) y
  rw [show (fields g (pad T.ap k 8 g) (record2 g a b) ++ suffix).length = 13 from rfl] at u
  exact (steps_conv (toSteps (h k q x))).trans
    (keep.trans (steps_conv ((fill v suffix).trans u)))

theorem lastField (h : Acts m g) (a b x : T n) :
    Steps (record2 g a b ⬝ pad T.ap k 8 x) (x ⬝ b) :=
  (toSteps (pairAction h a b (pad T.ap k 8 x))).trans
    ((removePad [tw 18,tw 8,spare,b,tw 3,record1 g b,k ⬝ execute T.ap k b,a] x).app (.refl b))

end FrontierResearch.SingleArbitrary1215
