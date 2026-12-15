import FrontierResearch.Last1215Record

/-! Return and compute modes use the same body. One step in compute
mode leaves exactly h+32 copies of K after the continuation. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open T Parallel Head
open HaltCost (Strict)
open SingleArbitrary1215 (toSteps rawPath dropK feed fill tw reduceTag selectFirst selectLast)
open Cancel (steps_conv)

variable {n h : Nat} {m : CL} {g a b d p q s t x y z : T n}

theorem extractG (u : Acts m h g) (d q y : T n) :
    Steps (engine T.ap (key T.ap (recd g d q y)) (recd g d q y)) g := by
  have f := betaMap n
  have a := f.engine (self u d q y) (.refl (recd g d q y))
  have s := f.field (.refl k) (details u d q y)
  exact a.trans (((s.trans (right u _ _)).app (.refl k)).trans (left u _ _))

theorem extractSwitch (u : Acts m h g) (d q y : T n) :
    let v := recd g d q y
    let i := key T.ap v
    Steps (switch T.ap i (engine T.ap i v) v)
      (select T.ap d k (k ⬝ execute T.ap k g q)) := by
  let v := recd g d q y
  have f := betaMap n
  have s := f.switch (self u d q y) (extractG u d q y) (.refl v)
  have j := details u d q y
  have t := (j.app (.refl k)).trans (left u _ _)
  have z := (f.field (.refl k) j).trans (right u _ _)
  have b := (f.field (.refl k) z).trans (right u _ _)
  exact s.trans (f.select t (.refl k) ((Steps.refl k).app (f.execute (.refl k) (.refl g) b)))

theorem compute (u : Acts m h g) (q : T n) :
    Strict (call T.ap k g q) (trail T.ap k (h+32) (execute T.ap k g q)) := by
  let x := recd g (k ⬝ k) q k
  let i := key T.ap x
  let j := switch T.ap i (engine T.ap i x) x
  let y := pad T.ap (test T.ap i (engine T.ap i x) m) 5
    (pad T.ap i h (layers T.ap i (engine T.ap i x) x 5))
  have z : Steps j (k ⬝ execute T.ap k g q) :=
    (extractSwitch u (k ⬝ k) q k).trans (selectLast _ _)
  have mid := (z.app (.refl y)).trans (dropK _ _)
  exact HaltCost.extend (run u x) ((betaMap n).trail (self u _ _ _) _ mid)

theorem layerRun (u : Acts m h g) (y : T n) :
    Steps (layer T.ap k g y) (pad T.ap k 6 y) := by
  let v := pad T.ap k 6 y
  have i : Steps (check T.ap g v (tw 3) k) k :=
    (emit u v (tw 3) k).trans (reduceTag [v ⬝ k,rest m h k,k ⬝ k] 0)
  have j : Steps (check T.ap g v k k) (pad T.ap k 4 y) :=
    (emit u v k k).trans (((dropK _ _).app (.refl _)).trans
      (remove [k,k ⬝ k] (pad T.ap k 4 y)))
  exact i.app (i.app j)

theorem padAdd (i j : Nat) (z : T n) :
    pad T.ap k i (pad T.ap k j z) = pad T.ap k (j+i) z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pad,ih,← Nat.add_assoc];rfl

theorem layerRuns (u : Acts m h g) (y : T n) (i : Nat) :
    Steps (layers T.ap k g y i) (pad T.ap k (6*i) y) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [Nat.mul_succ,← padAdd]
    exact (layerRun u (layers T.ap k g y i)).trans ((betaMap n).pad (.refl k) 6 ih)

theorem cancelTrail (i j : Nat) (z : T n) :
    Steps (trail T.ap k i (pad T.ap k (j+i) z)) (pad T.ap k j z) := by
  induction i generalizing j with
  | zero => exact .refl _
  | succ i ih =>
    rw [trail,show j+(i+1)=j+1+i by omega]
    exact ((ih (j+1)).app (.refl k)).trans (dropK _ _)

def Success (m : CL) (g : T n) := Steps (test T.ap k g m) k
abbrev ret (g y : T n) := recd g k k y

theorem returns (u : Acts m h g) (ok : Success m g) (y : T n) :
    Steps (rest m h (ret g y)) (pad T.ap k 4 (ret g y)) := by
  let x := ret g y
  have f := betaMap n
  have v := self u k k y
  have w := extractG u k k y
  have p := (f.test v w m).trans ok
  have j := (extractSwitch u k k y).trans (selectFirst _ _)
  have l := (f.layers v w (.refl x) 5).trans (layerRuns u x 5)
  have a := j.app (f.pad p 5 (f.pad v h l))
  rw [padAdd,padAdd] at a
  have a₁ : Steps _ (pad T.ap k (6*5+h+5+1) x) := a
  rw [show 6*5+h+5+1=4+(h+32) by omega] at a₁
  exact (f.trail v (h+32) a₁).trans (cancelTrail _ _ _)

end FrontierResearch.Last1215
