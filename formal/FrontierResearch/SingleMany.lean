import FrontierResearch.SinglePair

/-! Multiple trailing copies. The rule has m separate t arguments in
front, j nested applications, and r+1 arguments after the inner child. -/
namespace FrontierResearch.SingleMany
open T SingleWire SingleLength
open SingleSeries (pad list iter list_succ list_zero iter_succ drop)
open TriadRows (Row kr)
open LastBlock (basis)

def rule (m j : Nat) : Nat → Row
  | 0 => SingleSeries.rule m j
  | r+1 => .fork (rule m j r) kr

theorem body (m j r : Nat) (a b z : T n) :
    sub (cons z (cons b (cons a Empty.elim))) (rule m j r).term =
      list (list b a m ⬝ iter a z j) a (r+1) := by
  induction r with
  | zero =>
    rw [rule,SingleSeries.rule,Body.term,Body.term,sub,sub,SingleSeries.read_list,
      SingleSeries.read_iter]
    rfl
  | succ r ih => rw [rule,Body.term,sub,ih]; rfl

theorem act (m j r : Nat) (a b x : T n) :
    Conv (u (rule m j r) ⬝ a ⬝ b ⬝ x) (list (list b a m ⬝ iter a x j) a (r+1)) := by
  have h := (Conv.ap (RankPack.two (rule m j r).term a b) (.refl x)).trans
    (Conv.beta (rule m j r).term x (cons b (cons a Empty.elim)))
  rw [body] at h
  exact h

theorem carry {x y : T n} (h : Conv x y) (z : T n) (r : Nat) :
    Conv (list x z r) (list y z r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact .ap ih (.refl _)

theorem operands (x a : T n) (r : Nat) : Added x r (list x a r) := by
  induction r with
  | zero => exact .same (.refl _)
  | succ r ih => exact .push ih (.refl _)

theorem more {x y : T n} (h : Added x i y) (a : T n) (r : Nat) : Added x (i+r) (list y a r) :=
  merge h (operands y a r)

theorem first (x a : T n) (r : Nat) : list x a (r+1) = list (x ⬝ a) a r := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun z => z ⬝ a) ih

def call (m j r : Nat) (a b : T n) := u (rule m j r) ⬝ a ⬝ pad m b

theorem run (m j r : Nat) (a b x : T n) :
    Conv (call m j r a b ⬝ x) (list (b ⬝ iter a x j) a (r+1)) :=
  (act _ _ _ _ _ _).trans (carry (.ap (drop m b a) (.refl _)) _ _)

theorem linear {a : T (n+1)} (h : Old (rule m j r) a) :
    Context (rule m j r) (call m j r a) :=
  .left (old_ap (old_u _) h) (SingleSeries.pad_context _ _)

theorem old_call {a b : T (n+1)} (h : Old (rule m j r) a) (g : Old (rule m j r) b) :
    Old (rule m j r) (call m j r a b) := plug (linear h) g

theorem ready {a b : T (n+1)} (h : Old (rule m j r) a) (g : Old (rule m j r) b) :
    Exposes (rule m j r) (call m j r a b) := expose_u h (SingleSeries.old_pad _ g)

theorem select (m j r : Nat) (x p w : T n) :
    Conv (u (rule m j r) ⬝ x ⬝ pad (m+r+1) p ⬝ w) (p ⬝ x) := by
  have eq : m+r+1 = m+(r+1) := by omega
  rw [eq,pad_add]
  have a := run m j r x (pad (r+1) p) w
  exact a.trans (.ap ((carry (k_two _ _) _ _).trans (drop r p x)) (.refl _))

end FrontierResearch.SingleMany
