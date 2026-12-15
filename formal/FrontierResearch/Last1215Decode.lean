import FrontierResearch.Last1215Modes
import FrontierResearch.Last1215Machine

/-! Data for the interpreter live in ordinary, unmarked β terms.
Both stack underflow and a success marker with extra arguments reject. -/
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

open SingleTrace (Raw X F)
open SingleArbitrary1215 (branch0 branch1 branch2 branch3 branch4)

def value (g : T n) : Raw → T n
  | .name none => atom T.ap k g 3
  | .name (some none) => atom T.ap k g 4
  | .k => atom T.ap k g 0
  | .u => atom T.ap k g 1
  | .ap a b => node T.ap k g (value g a) (value g b)

def cells (g : T n) : List Raw → T n
  | [] => empty T.ap k g
  | a::l => push T.ap k g (value g a) (cells g l)

abbrev job (g : T n) (p : Raw) (s : List Raw) := invoke T.ap k g (value g p) (cells g s)
abbrev answer (g : T n) (p : Raw) (s : List Raw) :=
  execute T.ap k g (obj g (value g p) (cells g s))

theorem sourceValue (g : T n) (m : CL) : value g (program m) = encode T.ap k g m := by
  induction m with
  | k | s => rfl
  | ap f x a b => rw [program,value,encode,a,b]

theorem startJob (g : T n) (m : CL) : job g (program m) [F,X] = test T.ap k g m := by
  unfold job
  rw [sourceValue]
  rfl

theorem applyPair (u : Acts m h g) (a b s : T n) :
    Steps (execute T.ap k g (obj g (obj g a b) s)) (dispatch T.ap k g a b s) := by
  have f := betaMap n
  have t := left u (obj g a b) s
  have i := (t.app (.refl k)).trans (left u _ _)
  have j := (f.field (.refl k) t).trans (right u _ _)
  exact f.dispatch (.refl k) (.refl g) i j (right u _ _)

theorem pickK (u : Acts m h g) (s : List Raw) :
    Steps (answer g .k s) (doK T.ap k g (cells g s)) :=
  (applyPair u (tw 0) k (cells g s)).trans (branch0 _ _ _ _ _)

theorem pickS (u : Acts m h g) (s : List Raw) :
    Steps (answer g .u s) (doS T.ap k g (cells g s)) :=
  (applyPair u (tw 1) k (cells g s)).trans (branch1 _ _ _ _ _)

theorem pickAp (u : Acts m h g) (p q : Raw) (s : List Raw) :
    Steps (answer g (.ap p q) s) (job g p (q::s)) := by
  let a := value g p
  let b := value g q
  have v := applyPair u (tw 2) (obj g a b) (cells g s)
  have f := betaMap n
  exact (v.trans (branch2 _ _ _ _ _)).trans
    (f.invoke (.refl k) (.refl g) (left u a b)
      (f.push (.refl k) (.refl g) (right u a b) (.refl _)))

theorem pickStop (u : Acts m h g) (s : List Raw) :
    Steps (answer g X s) (doStop T.ap k (cells g s)) :=
  (applyPair u (tw 3) k (cells g s)).trans (branch3 _ _ _ _ _)

theorem rejected (u : Acts m h g) (s : List Raw) :
    Steps (answer g F s) (k ⬝ k) :=
  (applyPair u (tw 4) k (cells g s)).trans (branch4 _ _ _ _ _)

theorem accepted (u : Acts m h g) : Steps (answer g X []) k :=
  (pickStop u []).trans (((betaMap n).select (left u (k ⬝ k) k)
    (.refl (k ⬝ k)) (.refl k)).trans (selectLast _ _))

theorem extra (u : Acts m h g) (p : Raw) (s : List Raw) : Steps (answer g X (p::s)) (k ⬝ k) :=
  (pickStop u (p::s)).trans (((betaMap n).select (left u k (obj g (value g p) (cells g s)))
    (.refl (k ⬝ k)) (.refl k)).trans (selectFirst _ _))

abbrev cons (g a b : T n) := push T.ap k g a b

theorem nonempty (u : Acts m h g) (v : Steps t (cons g a b)) (y : T n) :
    Steps (guard T.ap k t y) y := by
  have p := (v.app (.refl k)).trans (left u k (obj g a b))
  exact ((betaMap n).select p (.refl y) (.refl _)).trans (selectFirst _ _)

theorem underflow (u : Acts m h g) (v : Steps t (empty T.ap k g)) (y : T n) :
    Steps (guard T.ap k t y) (k ⬝ k) := by
  have p := (v.app (.refl k)).trans (left u (k ⬝ k) k)
  exact ((betaMap n).select p (.refl y) (.refl _)).trans (selectLast _ _)

theorem top (u : Acts m h g) (v : Steps t (cons g a b)) : Steps (hd T.ap k t) a :=
  ((((betaMap n).field (.refl k) v).trans (right u k (obj g a b))).app
    (.refl k)).trans (left u a b)

theorem tail (u : Acts m h g) (v : Steps t (cons g a b)) : Steps (tl T.ap k t) b :=
  ((betaMap n).field (.refl k)
    (((betaMap n).field (.refl k) v).trans (right u k (obj g a b)))).trans (right u a b)

end FrontierResearch.Last1215
