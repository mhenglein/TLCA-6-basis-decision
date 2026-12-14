import FrontierResearch.SingleSpelling

/-! Two leading copies allow two calls to U. Selecting bare U costs exactly one more operand than selecting U p. The prefix through a double D appends operands with no outside trigger. -/
namespace FrontierResearch.SingleWordStock
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleSeries (list iter_succ)
open SingleMany (first more operands)
open SingleWord (Word)
variable {s : Spec}

def N (s : Spec) := s.m+s.r
def B (s : Spec) := N s+N s
abbrev U (s : Spec) : T n := u (row s)

theorem pair (h : 2 ≤ s.m) (a b x : T n) :
    Added (b ⬝ a ⬝ a) (N s) (U s ⬝ a ⬝ b ⬝ x) := by
  refine before ?_ (act s a b x)
  rw [show N s = s.m-2+1+R s by unfold N R;omega]
  apply more
  apply Added.push (a := spell a x s.w) _ (.refl _)
  have eq : list b a s.m = list (b ⬝ a ⬝ a) a (s.m-2) := by
    conv => lhs; rw [show s.m = s.m-2+1+1 by omega,first,first]
  rw [eq]
  exact operands _ _ _

theorem double (h : 2 ≤ s.m) (a p x : T n) :
    Added (a ⬝ p ⬝ p) (B s) (U s ⬝ a ⬝ (U s ⬝ p) ⬝ x) :=
  merge (pair h p a a) (pair h a (U s ⬝ p) x)

theorem short (h : 2 ≤ s.m) (a x : T n) :
    Added (a ⬝ a ⬝ a) (B s-1) (U s ⬝ a ⬝ U s ⬝ x) := by
  have v := pair h a (U s) x
  rw [show N s = N s-1+1 by unfold N;omega] at v
  obtain ⟨z,e⟩ := strip v
  rw [show B s-1 = N s+(N s-1) by unfold B N;omega]
  exact merge (pair h a a z) e

theorem two (x a b : T n) : Added x 2 (x ⬝ a ⬝ b) :=
  .push (.push (.same (.refl _)) (.refl _)) (.refl _)

theorem powers (h : 2 ≤ s.m) (x p : T n) (j : Nat) :
    Added x (2+B s*j) (iter (U s) x j ⬝ iter (U s) p j ⬝ iter (U s) p j) := by
  induction j with
  | zero => rw [Nat.mul_zero]; exact two _ _ _
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact merge ih (double h _ _ _)

theorem bare (h : 2 ≤ s.m) (x : T n) (j : Nat) :
    Added x (1+B s*(j+1)) (iter (U s) x (j+1) ⬝ U s ⬝ U s) := by
  rw [Nat.mul_succ,show 1+(B s*j+B s) = 2+B s*j+(B s-1) by unfold B N;omega]
  exact merge (powers h x x j) (short h _ _)

def Triple (s : Spec) (w : Word) (n : Nat) := ∃ i, ∀ x : T n,
  let p := spell (U s) x w
  Added x i (p ⬝ p ⬝ p)

def Trigger (s : Spec) (w : Word) (n : Nat) := ∃ i, ∀ x y : T n,
  Added x i (spell (U s) x w ⬝ U s ⬝ y)

theorem both (h : 2 ≤ s.m) (w : Word) (n : Nat) : Triple s w n ∧ Trigger s w n := by
  induction w with
  | start =>
    exact ⟨⟨2+B s,fun x => merge (two x x x) (double h x x _)⟩,
      ⟨2+(B s-1),fun x y => merge (two x x x) (short h x y)⟩⟩
  | L w ih =>
    obtain ⟨i,v⟩ := ih.1
    exact ⟨⟨i+B s,fun x => merge (v x) (double h _ _ _)⟩,
      ⟨i+(B s-1),fun x y => merge (v x) (short h _ y)⟩⟩
  | D w ih =>
    obtain ⟨i,v⟩ := ih.2
    exact ⟨⟨i+1,fun x => .push (v x _) (.refl _)⟩,⟨i+1,fun x y => .push (v x _) (.refl _)⟩⟩

def sigma (s : Spec) (w : Word) (x : T n) := spell (U s) x (.D (.D w))

theorem appends (h : 2 ≤ s.m) (w : Word) (n : Nat) :
    ∃ t, ∀ x : T n, Added x t (sigma s w x) := by
  obtain ⟨i,v⟩ := (both h w n).2
  exact ⟨i,fun x => v x _⟩

end FrontierResearch.SingleWordStock
