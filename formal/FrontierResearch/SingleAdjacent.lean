import FrontierResearch.SingleCycles

/-! A sufficient local test for a list of consecutive pairs. No commutation of controls is used. -/
namespace FrontierResearch.SingleAdjacent
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleDeck
def Reset (f x y : T 1) := Conv (f ⬝ x ⬝ y) f

def Touches (f x : T 1) : Terms → Prop
  | [] => True
  | y :: _ => Reset f x y

def Safe (f : T 1) : Terms → Prop
  | [] => True
  | x :: t => Touches f x t ∧ Safe f t

def Even (l : Terms) := l.length % 2 = 0
def Back (f : T 1) (l : Terms) := Conv (app f l) f
def Paired (f : T 1) (l : Terms) := Even l → Back f l

variable {f x y : T 1} {l t : Terms}

theorem test {l : Terms} (q : Safe f l) : Paired f l := by
  intro e
  match l with
  | [] => exact .refl _
  | [_] => contradiction
  | a :: b :: t =>
    have h : Reset f a b ∧ Touches f b t ∧ Safe f t := q
    have v : Even t := by
      unfold Even at *
      rw [List.length_cons,List.length_cons] at e
      omega
    exact (lift h.1 t).trans (test h.2.2 v)

theorem constant (n : Nat) (a : Reset f x x) (v : Touches f x t) (h : Safe f t) :
    Safe f (copies x n ++ t) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [SingleList.first,List.cons_append,Safe]
    refine ⟨?_,ih⟩
    cases n with
    | zero => exact v
    | succ n => rw [SingleList.first,List.cons_append]; exact a

theorem endSame (n : Nat) (a : Reset f x x) : Safe f (copies x n) := by
  have v := constant (t := []) n a trivial trivial
  rwa [List.append_nil] at v

theorem any (h : ∀ a, Reset f x a) (t : Terms) : Touches f x t := by
  cases t with
  | nil => trivial
  | cons => exact h _

theorem beginCopies (a : Reset f x y) (v : Touches f x t) (n : Nat) :
    Touches f x (copies y n ++ t) := by
  cases n with
  | zero => exact v
  | succ n => rw [SingleList.first,List.cons_append]; exact a

theorem starts (a : Reset f x y) (h : 1 ≤ n) (t : Terms) :
    Touches f x (copies y n ++ t) := by
  rw [once y h,List.cons_append]
  exact a

theorem finish (a : Reset f x y) (n : Nat) : Touches f x (copies y n) := by
  cases n with
  | zero => trivial
  | succ n => rw [SingleList.first]; exact a

theorem evenPair (x y : T 1) (n : Nat) : Even (copies x n ++ copies y n) := by
  unfold Even
  rw [List.length_append,size,size]
  omega

theorem pair (a : Reset f x x) (b : Reset f x y) (c : Reset f y y) (n : Nat) :
    Back f (copies x n ++ copies y n) :=
  test (constant n a (finish b n) (endSame n c)) (evenPair _ _ _)

theorem pass (a : Even l) (b : Back f l) (c : Paired f t) : Paired f (l ++ t) := by
  intro e
  have q : Even t := by
    unfold Even at *
    rw [List.length_append] at e
    omega
  unfold Back
  rw [append]
  exact (lift b t).trans (c q)

end FrontierResearch.SingleAdjacent
