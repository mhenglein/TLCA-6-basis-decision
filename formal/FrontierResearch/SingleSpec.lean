import FrontierResearch.SingleSpot

/-! In the positive leading branch the iteration count may be assumed at most the trailing count. -/
namespace FrontierResearch.SingleSpec
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpot SingleDeck

structure Spec extends Counts where
  m : Nat
  pos : 1 ≤ m
  le : J ≤ R

namespace Notation
abbrev op (s : Spec) := U s.toCounts s.m
abbrev wrap (s : Spec) := W s.toCounts s.m
abbrev ok (s : Spec) := Known s.toCounts s.m
abbrev code (s : Spec) := line s.toCounts s.m
end Notation
open Notation

def M (s : Spec) := s.m + s.R
def B (s : Spec) := M s + s.R
def H (s : Spec) := s.J*M s + B s
def add (s : Spec) (a x : T 1) := copies a s.m ++ iter a x s.J :: copies a s.R

theorem three (s : Spec) : 3 ≤ M s := by
  have := s.pos
  have := s.two
  unfold M
  omega

theorem rise (s : Spec) (k : Nat) : k ≤ s.J*k := by
  have d := Nat.mul_le_mul_right k s.one
  rwa [Nat.one_mul] at d

theorem start (s : Spec) (a x : T 1) :
    add s a x = a :: (copies a (s.m-1) ++ iter a x s.J :: copies a s.R) := by
  rw [add,once a s.pos,List.cons_append]

theorem sum (s : Spec) (a x : T 1) : (add s a x).length = M s + 1 := by
  rw [add,List.length_append,List.length_cons,size,size,M,Nat.add_assoc]

theorem endAdd (s : Spec) (a x : T 1) : Last (add s a x) a :=
  keep _ (keepOne _ (many _ (Nat.le_trans (by decide) s.two)))

theorem reduce (s : Spec) (a b x : T 1) (l : Terms) :
    Conv (app (op s ⬝ a) (b :: x :: l)) (app b (add s a x ++ l)) :=
  go _ _ _ _ _ _

end FrontierResearch.SingleSpec
