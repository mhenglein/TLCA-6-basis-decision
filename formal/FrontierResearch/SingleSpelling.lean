import FrontierResearch.SingleDifference

/-! Bare lists on either side of a literal word. Use the physical number of leading copies m and index the trailing count R by its predecessor r. -/
namespace FrontierResearch.SingleSpelling
open T SingleWire SingleLength
open SingleSeries (pad iter)

open SingleSeries (list drop old_pad)
open SingleWord (Word fold)
open SingleBalance (Balanced)
open SingleMany (carry operands more)
open SingleShape (dot)
open TriadRows (Row kr hole)
open LastBlock (basis)

structure Spec where
  m : Nat
  r : Nat
  w : Word

def R (s : Spec) := s.r+1
def M (s : Spec) := s.m+s.r+1
def row (s : Spec) := SingleWord.rule (List.replicate s.m dot) s.w (List.replicate s.r dot)
def W (s : Spec) (a b : T n) := u (row s) ⬝ a ⬝ pad s.m b
def spell (a x : T n) := fold T.ap a x

def lefts : Word → Nat
  | .start => 1
  | .L w => lefts w + 1
  | .D w => lefts w

def rights : Word → Nat
  | .start => 0
  | .L w => rights w
  | .D w => rights w + 1

def J (s : Spec) := lefts s.w
def D (s : Spec) := rights s.w

theorem positive (w : Word) : 1 ≤ lefts w := by
  induction w with
  | start => exact Nat.le_refl _
  | L _ ih => exact Nat.le_succ_of_le ih
  | D _ ih => exact ih

theorem weight (h : Balanced w d) : lefts w = rights w + d := by
  induction h with
  | start => rfl
  | L _ ih => rw [lefts,rights,ih,Nat.add_assoc]
  | D _ ih => rw [lefts,rights,ih];omega

theorem word (a b x : T n) (w : Word) :
    sub (cons x (cons b (cons a Empty.elim))) (fold Body.fork kr hole w).term =
      spell a x w := by
  unfold spell
  induction w with
  | start => rfl
  | L _ ih | D _ ih => rw [fold,Body.term,sub,fold,ih]; rfl

theorem body (s : Spec) (a b x : T n) :
    sub (cons x (cons b (cons a Empty.elim))) (row s).term =
      list (list b a s.m ⬝ spell a x s.w) a (R s) := by
  rw [row,SingleWord.rule,SingleDifference.copies,Body.term,sub,Body.term,sub,
    SingleDifference.copies,word,R,SingleMany.first]
  rfl

theorem act (s : Spec) (a b x : T n) :
    Conv (u (row s) ⬝ a ⬝ b ⬝ x) (list (list b a s.m ⬝ spell a x s.w) a (R s)) := by
  have h := (Conv.ap (RankPack.two (row s).term a b) (.refl x)).trans
    (Conv.beta (row s).term x (cons b (cons a Empty.elim)))
  rw [body] at h
  exact h

variable {s : Spec}

theorem ready {a b : T (n+1)} (ha : Old (row s) a) (hb : Old (row s) b) :
    Exposes (row s) (W s a b) := expose_u ha (old_pad s.m hb)

theorem allowed {a b : T (n+1)} (ha : Old (row s) a) (hb : Old (row s) b) :
    Old (row s) (W s a b) := old_ap (old_ap (old_u _) ha) (old_pad _ hb)

theorem run (s : Spec) (a b x : T n) :
    Conv (W s a b ⬝ x) (list (b ⬝ spell a x s.w) a (R s)) :=
  (act _ _ _ _).trans (carry (.ap (drop s.m b a) (.refl _)) _ _)

theorem give (s : Spec) (a b x : T n) :
    Added (b ⬝ spell a x s.w) (R s) (W s a b ⬝ x) :=
  before (operands _ _ _) (run _ _ _ _)

theorem select (s : Spec) (x p y : T n) :
    Conv (u (row s) ⬝ x ⬝ pad (M s) p ⬝ y) (p ⬝ x) := by
  rw [show M s = s.m+(s.r+1) by rfl,pad_add]
  exact (run s x (pad (s.r+1) p) y).trans
    (.ap ((carry (k_two _ _) _ _).trans (drop s.r p x)) (.refl _))

theorem padded {a : T n} (h : Balanced w d) (v : Wraps a (i+1)) (x : T n) :
    Conv (spell a x w) (pad (lefts w*i+d) x) := by
  induction h with
  | start => rw [lefts,Nat.one_mul];exact v _
  | @L w d _ ih =>
    have z := (v (spell a x w)).trans (SingleTail.pad_conv ih _)
    rw [← pad_add,show i+1+(lefts w*i+d) = lefts (.L w)*i+(d+1) by
      rw [lefts,Nat.succ_mul];omega] at z
    exact z
  | D _ ih => exact (Conv.ap ih (.refl _)).trans (k_two _ _)

theorem padK (h : Balanced w d) (x : T n) : Conv (spell k x w) (pad d x) := by
  have t := padded h (simple_k _) x
  rw [Nat.mul_zero,Nat.zero_add] at t
  exact t

end FrontierResearch.SingleSpelling
