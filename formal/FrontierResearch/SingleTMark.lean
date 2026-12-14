import FrontierResearch.SingleTFill

/-! Construct two selectable copies in the outer-t order. Two
successive uses of C are required to supply the requested operand. -/
namespace FrontierResearch.SingleTMark
open T SingleWire SingleLength SingleGrade SingleTerms
open SingleTail (Form pair shift)
open SingleSeries (pad old_pad)
open SingleShape (Block dot)
open SingleRetract (eval degrees)
open SingleDouble (Tag Read Mark)
open SingleTFill (C cost)

def G (f : Form) (y : T 1) := U f ⬝ k ⬝ pad f.qs.length y

def store (f : Form) (p q : Block) (a y : T 1) :=
  W f (U f ⬝ pad f.ps.length (G f y)) (SingleTFill.send f p q (C q a))

def input (f : Form) (q : Block) (a x : T 1) := inner f x (C q a)

variable {f : Form} {p q b d : Block} {ps qs ts : List Block}

theorem path (s : f.swap = false) {a : T 1} (o : Known f a) (p q : Block) :
    SingleDeliver.Right f (0+f.qs.length+1+f.ps.length+1+f.qs.length+1) (store f p q a) := by
  have v := SingleTFill.old_send (old_pad (degrees q) o) p q
  unfold store W SingleTail.call pair G
  simp only [if_neg (show ¬ f.swap = true by simp [s])]
  exact .more (old_ap (old_u _) (old_pad _ v)) (SingleDeliver.layers
    (.more (old_u _) (SingleDeliver.layers
      (.more (old_ap (old_u _) (old_k _)) (SingleDeliver.layers .here _)) _)) _)

theorem deliver (s : f.swap = false) (e : f.ps = ps ++ [p]) (l : f.qs = q :: qs)
    (a y x : T 1) :
    let z := input f q a x
    Added (args z k f.ps ⬝ (y ⬝ z)) (R f+R f+cost f p+R f)
      (store f p q a y ⬝ x) := by
  let z := input f q a x
  have w := all f (pad f.qs.length y) k z
  have v := lead f x (G f y) (C q a)
  unfold pair at v w
  rw [if_neg (by simp [s])] at v w
  have t := shift (arg _ (take f y z)) w
  have g := SingleTFill.action s e l (C q a) (U f ⬝ pad f.ps.length (G f y) ⬝ x)
  exact merge (merge (merge t v) g) (SingleTail.all f _ _ _)

theorem marker (s : f.swap = false) (e : f.ps = ps ++ [p]) (l : f.qs = q :: qs)
    (r : f.ps = b :: d :: ts) :
    Mark f (f.qs.length + degrees b + ts.length)
      (R f+R f+cost f p+f.rest.length) 1 (0+f.qs.length+1+f.ps.length+1+f.qs.length+1) := by
  intro a o
  refine ⟨_,path s o p q,fun y x => ?_⟩
  let z := input f q a x
  have t : Added (x ⬝ a) (f.qs.length + degrees b) (eval z b) :=
    merge (SingleTFill.first l a x) (SingleRear.spine z b)
  have v : Added (eval z b) ts.length (args z k f.ps) := by
    rw [r,args,args]
    exact shift (k_two _ _) (count _ _ _)
  exact ⟨_,_,merge t v,extra (.same (.refl y)) z,deliver s e l a y x⟩

open SinglePeriod (sum multiple)
open SingleOuterT (front inside period)

theorem first_period (s : f.swap = false) (h : High f) (v : f.ps = b :: ts) :
    Per f (degrees b) := by
  have l := period h (ps := []) (p := b) (ts := ts) v
  have t := front s h
  rw [v,List.length_cons] at t
  exact minus l t (by omega)

theorem main (s : f.swap = false) (h : High f) (e : f.ps = ps ++ [p]) (l : f.qs = q :: qs)
    (r : f.ps = b :: d :: ts) (u : d ≠ dot) : Per f 2 := by
  have v := marker s e l r
  have w := SingleOuterT.select (f := f) (ps := [b]) (p := d) (ts := ts) r
  have m := SingleDouble.gap h v w u
  have a := multiple (base h) (e := f.rest.length*(5+degrees p)) ⟨_,rfl⟩
  have j := inside s h
  have g := sum a (sum (sum j j) (sum (front s h) (first_period s h r)))
  have z : Per f (degrees p) := by
    apply minus m g
    unfold cost R
    rw [r,List.length_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    omega
  have y := period h (ts := []) e
  exact minus y z (by simp)

theorem parity (s : f.swap = false) (h : High f) (o : f.ps ≠ []) : Per f 2 := by
  cases l : f.qs with
  | nil =>
    have a := inside s h
    rw [l] at a
    exact multiple a (Nat.one_dvd _)
  | cons q qs =>
    obtain ⟨ps,p,e⟩ := (List.eq_nil_or_concat f.ps).resolve_left o
    rw [List.concat_eq_append] at e
    cases r : f.ps with
    | nil => exact False.elim (o r)
    | cons b u =>
      cases u with
      | nil =>
        have a := front s h
        rw [r] at a
        exact a
      | cons d ts =>
        rcases SingleOuterB.shape d with v | v
        · subst d
          have a := period h (ps := [b]) (p := dot) (ts := ts) r
          have z := front s h
          rw [r,List.length_cons,List.length_cons] at z
          have t : Per f 1 := minus z a (by simp [degrees])
          exact multiple t (Nat.one_dvd _)
        exact main s h e l r v

end FrontierResearch.SingleTMark
