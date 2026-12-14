import FrontierResearch.SingleBeaconBase

/-! Select an entry of a computed stack and account for its unused suffix. -/
namespace FrontierResearch.SingleBeaconList
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleMachine (Eqv arg pure)
open SingleOrbitBase (eval read step plug left strip applyK)
open SingleStaged (pad)
open SingleShadowSquare (square)
open SingleShape (Block dot)
local notation "K" => Raw.k
local notation "U" => Raw.u
open SingleBeaconBase

variable {r : Block} {p q x y z v w : Raw} {i j n m h s t : Nat} {xs : List Raw}

theorem pass (a : E r x y) (l : List Raw) : E r (stack x l) (stack y l) := by
  induction l generalizing x y with
  | nil => exact a
  | cons _ _ ih => exact ih (left a _)

theorem padPure (i : Nat) (a : pure p) : pure (pad i p) := by
  induction i with
  | zero => exact a
  | succ i ih => exact ih

theorem spend (a : E r x (pad m p)) (l : List Raw) (d : m = n+l.length) :
    E r (stack x l) (pad n p) := by
  induction l generalizing x m with
  | nil => simp at d; subst m; exact a
  | cons z l ih =>
    rw [List.length_cons,← Nat.add_assoc] at d
    subst m
    exact ih (strip a z) rfl

theorem less (a : E r x (pad m p)) (z : Raw) (d : m = n+1) : E r (x ⋄ z) (pad n p) := by
  subst m; exact strip a _

theorem select (a : E r x (pad i K)) (e : xs[i]? = some (pad m p))
    (b : i+2 ≤ xs.length) (d : m+i+2 = n+xs.length) :
    E r (stack x xs) (pad n p) := by
  induction xs generalizing i x with
  | nil => cases e
  | cons v l ih =>
    rw [List.length_cons] at d b
    cases i with
    | succ i => exact ih (strip a _) (by simpa using e) (by omega) (by omega)
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      cases l with
      | nil => simp at b
      | cons w l =>
        rw [List.length_cons] at d
        subst v
        exact spend (strip (left a _) w) l (by omega)

def width (h : Nat) := 2*h+200
def dist (h : Nat) := h+53
def offset (h : Nat) := h+123
def val (s j n : Nat) (x : Raw) := pad (s-j+5+n) x
def stop (s j : Nat) := pad (s-j+3) K
def kick (s : Nat) := pad (s-s+4) H

def front (r : Block) (J B z : Raw) := [J,eval r J,B,J,U ⋄ (K ⋄ B) ⋄ z]

structure Layout (r : Block) (J B L : Raw) (s : Nat) (req : List (Nat × Raw)) : Prop where
  runL : ∀ y z, ∃ xs : List Raw,
    E r (arm L y ⋄ z) (stack z ((J::eval r J::B::J::(U ⋄ (K ⋄ B) ⋄ z)::xs) ++ [y ⋄ z,z])) ∧
    xs.length = s ∧ (∀ j v, (j,v) ∈ req → xs[j-5]? = some v)

variable {J B L : Raw} {req : List (Nat × Raw)}

theorem dispatch (D : Layout r J B L s req)
    (a : E r (stack z (front r J B z)) (pad (j-5) K))
    (b : 5 ≤ j) (c : j ≤ s) (e : (j,pad (s-j+3+n) p) ∈ req) (y : Raw) :
    E r (arm L y ⋄ z) (pad n p ⋄ (y ⋄ z) ⋄ z) := by
  obtain ⟨l,g,w,f⟩ := D.runL y z
  apply g.trans
  rw [stack_append]
  exact left (left (select a (f _ _ e) (by omega) (by omega)) _) _

theorem output (D : Layout r J B L s req)
    (a : E r (stack z (front r J B z)) (pad (j-5) K))
    (b : 5 ≤ j) (c : j ≤ s) (e : (j,val s j n p) ∈ req) (y : Raw) :
    E r (arm L y ⋄ z) (pad n p) := by
  unfold val at e
  rw [show s-j+5+n=s-j+3+(n+2) by omega] at e
  apply (dispatch D a b c e y).trans
  exact strip (applyK _ _ _) _

end FrontierResearch.SingleBeaconList
