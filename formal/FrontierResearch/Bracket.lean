import FrontierResearch.Diagonal

/-! Bracket abstraction in equational SK. The newest argument has index zero. -/
namespace FrontierResearch.Bracket
open Diagonal

scoped infixl:70 " ⋄ " => CL.ap

inductive E (n : Nat) where
  | v (i : Fin n)
  | lit (t : CL)
  | ap (s t : E n)
open E
scoped infixl:70 " ⊚ " => E.ap

def run (ρ : Fin n → CL) : E n → CL
  | v i => ρ i
  | lit t => t
  | ap a b => run ρ a ⋄ run ρ b

def cut : E (n+1) → E n
  | v i => Fin.cases (lit clI) (fun j => lit .k ⊚ v j) i
  | lit t => lit .k ⊚ lit t
  | ap a b => lit .s ⊚ cut a ⊚ cut b

def push (x : CL) (ρ : Fin n → CL) : Fin (n+1) → CL := Fin.cases x ρ
def empty : Fin 0 → CL := Fin.elim0
def close (t : E 0) := run empty t

theorem beta (ρ : Fin n → CL) (t : E (n+1)) (x : CL) :
    Eqv (run ρ (cut t) ⋄ x) (run (push x ρ) t) := by
  induction t with
  | v i =>
    cases i using Fin.cases with
    | zero => exact cl_i x
    | succ j => exact Eqv.k_rule (ρ j) x
  | lit t => exact Eqv.k_rule t x
  | ap a b ha hb =>
    exact (Eqv.s_rule (run ρ (cut a)) (run ρ (cut b)) x).trans (.ap ha hb)

theorem beta1 (t : E 1) (x : CL) :
    Eqv (close (cut t) ⋄ x) (run (push x empty) t) :=
  beta empty t x

theorem beta2 (t : E 2) (x y : CL) :
    Eqv (close (cut (cut t)) ⋄ x ⋄ y) (run (push y (push x empty)) t) :=
  ((beta1 (cut t) x).app_right y).trans (beta _ t y)

theorem beta3 (t : E 3) (x y z : CL) :
    Eqv (close (cut (cut (cut t))) ⋄ x ⋄ y ⋄ z) (run (push z (push y (push x empty))) t) :=
  ((beta2 (cut t) x y).app_right z).trans (beta _ t z)

theorem beta4 (t : E 4) (x y z u : CL) :
    Eqv (close (cut (cut (cut (cut t)))) ⋄ x ⋄ y ⋄ z ⋄ u)
      (run (push u (push z (push y (push x empty)))) t) :=
  ((beta3 (cut t) x y z).app_right u).trans (beta _ t u)

theorem beta5 (t : E 5) (x y z u w : CL) :
    Eqv (close (cut (cut (cut (cut (cut t))))) ⋄ x ⋄ y ⋄ z ⋄ u ⋄ w)
      (run (push w (push u (push z (push y (push x empty))))) t) :=
  ((beta4 (cut t) x y z u).app_right w).trans (beta _ t w)

def fn1 (t : E 1) := close (cut t)
def fn2 (t : E 2) := fn1 (cut t)
def fn3 (t : E 3) := fn2 (cut t)
def fn4 (t : E 4) := fn3 (cut t)
def fn5 (t : E 5) := fn4 (cut t)

end FrontierResearch.Bracket
