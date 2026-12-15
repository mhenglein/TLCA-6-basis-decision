import FrontierResearch.Last1215Base

/-! The pair and the ten-field record. No evaluation is required
inside R to read the displayed fields. -/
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

abbrev rest (m : CL) (h : Nat) (x : T n) := block T.ap x m h
abbrev obj (g a b : T n) := pair T.ap k g a b
abbrev recd (g d q y : T n) := marker T.ap k g d q y
abbrev info (g d q : T n) := data T.ap k g d q
abbrev bundle (g d q : T n) := pad T.ap k 7 (info g d q)
abbrev tail3 (m : CL) (h : Nat) (x : T n) :=
  [rest m h (rest m h x), key T.ap (rest m h x),key T.ap x]

theorem emit (u : Acts m h g) (a b x : T n) :
    Steps (g ⬝ a ⬝ b ⬝ x) (b ⬝ (a ⬝ x) ⬝ rest m h x ⬝ (x ⬝ x)) := toSteps (u a b x)

theorem run (u : Acts m h g) (x : T n) :
    Strict (runner T.ap k g ⬝ x) (rest m h x) :=
  HaltCost.extend (u k (k ⬝ k) x)
    ((fill (dropK k (k ⬝ x)) [rest m h x,x ⬝ x]).trans (dropK _ _))

/-- One W with partial U as receiver. -/
theorem receive (u : Acts m h g) (a b x : T n) :
    Steps (g ⬝ a ⬝ (g ⬝ b) ⬝ x)
      (feed (a ⬝ x ⬝ (b ⬝ rest m h x)) (tail3 m h x)) :=
  (emit u a (g ⬝ b) x).trans ((emit u b (a ⬝ x) (rest m h x)).app (.refl _))

theorem front (u : Acts m h g) (a b x : T n) :
    Steps (readout T.ap k g a b ⬝ x)
      (feed (x ⬝ a ⬝ rest m h b ⬝ (b ⬝ b)) (tail3 m h x)) := by
  have v := (Steps.refl (g ⬝ (k ⬝ a) ⬝ x)).app (dropK b (rest m h x))
  have t := ((Steps.refl x).app (dropK a b)).app (.refl (rest m h b))
  exact (receive u (g ⬝ (k ⬝ a)) (k ⬝ b) x).trans
    (fill ((v.trans (emit u (k ⬝ a) x b)).trans (t.app (.refl _))) _)

theorem left (u : Acts m h g) (a b : T n) : Steps (obj g a b ⬝ k) a := by
  let c := pad T.ap k 3 b
  let args := (c ⬝ c)::tail3 m h k
  have p := front u (pad T.ap k 4 a) c k
  exact p.trans ((fill (dropK _ _) args).trans (remove args a))

theorem right (u : Acts m h g) (a b : T n) :
    Steps (field T.ap k (obj g a b)) b := by
  let c := pad T.ap k 3 b
  let tail := tail3 m h (tw 2 : T n)
  let f := pad T.ap k 4 a
  have p := front u f c (tw 2)
  have v := fill (reduceTag [f,rest m h c] 0) ((c ⬝ c)::tail)
  have t := (dropK (c ⬝ c) (rest m h (rest m h (tw 2)))).trans (dropK _ _)
  exact p.trans (v.trans ((fill t tail.tail).trans (remove tail.tail b)))

def extras (m : CL) (h : Nat) (c y x : T n) :=
  [rest m h c,c ⬝ c] ++ tail3 m h x ++ (y ⬝ rest m h x)::tail3 m h x

theorem fields (u : Acts m h g) (d q y x : T n) :
    Steps (recd g d q y ⬝ x) (feed (x ⬝ tw 19) (extras m h (bundle g d q) y x)) :=
  (receive u (table T.ap k g d q) y x).trans
    (fill (front u (tw 19) (bundle g d q) x) ((y ⬝ rest m h x)::tail3 m h x))

theorem self (u : Acts m h g) (d q y : T n) :
    Steps (key T.ap (recd g d q y)) k := by
  let z := recd g d q y
  let l := extras m h (bundle g d q) y z
  let l' := extras m h (bundle g d q) y (tw 19)
  have v := fields u d q y z
  have t := fields u d q y (tw 19)
  exact v.trans ((fill t l).trans (reduceTag (tw 19::(l' ++ l)) 0))

theorem details (u : Acts m h g) (d q y : T n) :
    Steps (field T.ap k (recd g d q y)) (info g d q) := by
  let c := bundle g d q
  let x : T n := tw 2
  let tail := tail3 m h x ++ (y ⬝ rest m h x)::tail3 m h x
  have v := fill (reduceTag [tw 19,rest m h c] 0) ((c ⬝ c)::tail)
  have t := (dropK (c ⬝ c) (rest m h (rest m h x))).trans (dropK _ _)
  exact (fields u d q y x).trans (v.trans ((fill t tail.tail).trans (remove tail.tail _)))

theorem payload (u : Acts m h g) (d q y : T n) :
    Steps (recd g d q y ⬝ tw 6) (feed y (rest m h (tw 6)::(tail3 m h (tw 6)).tail)) := by
  let c := bundle g d q
  let x : T n := tw 6
  let l := [tw 19,rest m h c,c ⬝ c] ++ tail3 m h x
  have v := fill (reduceTag l 0) ((y ⬝ rest m h x)::tail3 m h x)
  exact (fields u d q y x).trans (v.trans (fill (dropK _ _) (tail3 m h x).tail))

end FrontierResearch.Last1215
