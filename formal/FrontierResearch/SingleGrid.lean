import FrontierResearch.SingleLine

/-! Use the actual iteration and trailing counts. Retain the internal
index shift only at the interface to SingleMany. -/
namespace FrontierResearch.SingleGrid
open T SingleWire SingleList
open SingleSeries (pad iter)
open SingleLine (chain send controls)
open LastBlock (basis)

structure Counts where
  J : Nat
  R : Nat
  one : 1 ≤ J
  two : 2 ≤ R

def row (s : Counts) (m : Nat) := SingleMany.rule m s.J (s.R-1)
abbrev U (s : Counts) (m : Nat) := u (n := 1) (row s m)
abbrev W (s : Counts) (m : Nat) := SingleMany.call (n := 1) m s.J (s.R-1)
abbrev Known (s : Counts) (m : Nat) := Old (n := 0) (row s m)
abbrev line (s : Counts) (m : Nat) (p : T 1) := chain m s.J (s.R-1) p

theorem back (s : Counts) : s.R-1+1 = s.R :=
  Nat.sub_add_cancel (Nat.le_trans (by decide) s.two)

theorem run (s : Counts) (m : Nat) (a b x : T 1) :
    Conv (W s m a b ⬝ x) (app (b ⬝ iter a x s.J) (copies a s.R)) := by
  have e := SingleList.run m s.J (s.R-1) a b x
  rw [back] at e
  exact e

theorem step (s : Counts) (m : Nat) (a b x : T 1) :
    Conv (U s m ⬝ a ⬝ b ⬝ x)
      (app b (copies a m ++ iter a x s.J :: copies a s.R)) := by
  have e := SingleList.step m s.J (s.R-1) a b x
  rw [back] at e
  exact e

theorem pair (s : Counts) (m : Nat) {a b : T 1} {l t : Terms}
    (wa : Writes a l) (wb : Writes b t) :
    Writes (W s m a b) (blocks l s.J ++ t ++ copies a s.R) := by
  have e := SingleList.pair m s.J (s.R-1) wa wb
  rw [back] at e
  exact e

theorem supply (s : Counts) (m : Nat) (p x : T 1) (ops : Terms) :
    Conv (line s m p ops ⬝ x) (app (p ⬝ send s.J ops x) (controls s.R ops)) := by
  have e := SingleLine.run m s.J (s.R-1) p ops x
  rw [back] at e
  exact e

theorem complete (s : Counts) (m : Nat) {p : T 1} {n k : Nat}
    (o : Known s m p) (v : SingleNet.Action p n k) (l : s.R < n-k) :
    Complete (basis (row s m)) := by
  rcases s with ⟨j,r,a,b⟩
  cases j with
  | zero => contradiction
  | succ j =>
    match r with
    | 0 | 1 => contradiction
    | r+2 => exact SingleLine.sufficient (j := j) (r := r) (m := m) o v l

theorem use_first (s : Counts) (x a : T 1) :
    Conv (iter (k ⬝ x) a s.J) x := by
  have h := s.one
  generalize s.J = j at *
  cases j with
  | zero => contradiction
  | succ => exact k_two _ _

theorem first (s : Counts) (a : T 1) :
    copies a s.R = a :: copies a (s.R-1) := by
  have e := SingleList.first a (s.R-1)
  rw [back] at e
  exact e

theorem final (s : Counts) (a : T 1) :
    copies a s.R = copies a (s.R-1) ++ [a] := by
  have e := SingleList.final a (s.R-1)
  rw [back] at e
  exact e

theorem inner (s : Counts) (a : T 1) :
    copies a s.R = a :: a :: copies a (s.R-2) := by
  have h := s.two
  rw [first,show s.R-1 = (s.R-2)+1 by omega,SingleList.first]

theorem product (s : Counts) : s.R ≤ s.J * s.R := by
  have e := Nat.mul_le_mul_right s.R s.one
  rwa [Nat.one_mul] at e

end FrontierResearch.SingleGrid
