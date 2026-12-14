import FrontierResearch.SingleWordList

/-! A two-coefficient phase consumes one trigger. Its two choices increase the leading length by consecutive amounts, preserving any later slots. -/
namespace FrontierResearch.SingleWordPhase
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWord (Word)
open SingleWordLoad (finish)
open SingleWordStock (sigma powers bare)
open SingleLength (Added merge before)
open SingleBalance (Balanced)

structure Setup (s : Spec) where
  w : Word
  j : Nat
  d : Nat
  t : Nat
  wide : 2 ≤ s.m
  ends : s.w = finish w (j+1)
  balance : Balanced s.w (d+1)
  sigma_adds : ∀ x : T 1, Added x t (sigma s w x)

variable {s : Spec} {a p x y : T 1}

def factor (v : Setup s) := SingleWordStock.B s*v.j
def phase (s : Spec) (p x : T 1) := spell (U s ⬝ p) (spell (U s) x s.w) s.w
def Gain (s : Spec) (p : T 1) (b : Nat) :=
  ∀ x y, Added x (b+1) (phase s p x ⬝ y)

theorem large (v : Setup s) : 4 ≤ C s :=
  Nat.succ_le_succ (SingleWordLoad.pos v.wide s.w)

theorem outside (v : Setup s) : R s+2 ≤ C s := by
  have u := Nat.le_mul_of_pos_left (M s) (positive s.w)
  have h := v.wide
  unfold C SingleWordLoad.load
  unfold M at *
  unfold R
  omega

theorem leading (v : Setup s) (x p y : T 1) :
    Added (iter (U s) (sigma s v.w x) (v.j+1) ⬝ p ⬝ p)
      (C s-2) (phase s p x ⬝ y) := by
  have g := SingleWordLoad.prefixTwo v.wide s.w (spell (U s) x s.w) p y
  have e : spell (U s) x s.w = iter (U s) (sigma s v.w x) (v.j+1) := by
    rw [v.ends,SingleWordLoad.final]
  rw [← e]
  exact g

def small (v : Setup s) := v.t+SingleWordStock.B s*(v.j+1)+(C s-2)

theorem choices (v : Setup s) (i : Nat) (b : i ≤ 1) :
    ∃ p, Good s p ∧ Gain s p (small v+i) := by
  match i with
  | 0 =>
    refine ⟨_,old_u _,fun x y => ?_⟩
    rw [show small v+0+1 = v.t+(1+SingleWordStock.B s*(v.j+1))+(C s-2) by unfold small;omega]
    exact merge (merge (v.sigma_adds _) (bare v.wide _ _)) (leading v x (U s) y)
  | 1 =>
    have old (n : Nat) : Good s (iter (U s) (U s) n) := by
      induction n with
      | zero => exact old_u _
      | succ _ ih => exact old_ap (old_u _) ih
    refine ⟨_,old (v.j+1),fun x y => ?_⟩
    rw [show small v+1+1 = v.t+(2+SingleWordStock.B s*(v.j+1))+(C s-2) by unfold small;omega]
    exact merge (merge (v.sigma_adds _) (powers v.wide _ _ _)) (leading v x _ y)
  | _+2 => exfalso;omega

theorem trigger (g : Gain s p b) (e : Added (phase s p x) (n+1) y) :
    Added x (n+1+b) y := by
  obtain ⟨a,t⟩ := SingleLength.strip e
  rw [show n+1+b=b+1+n by omega]
  exact merge (g x a) t

theorem sum (n i : Nat) (e : i ≤ n+1) : ∃ j k, j ≤ n ∧ k ≤ 1 ∧ i=j+k := by
  exact ⟨min n i,i-n,by omega,by omega,by omega⟩

theorem congruence (d p : Nat) (e : 1 ≤ d) :
    ∃ i l, i < d ∧ p+i=d*l := by
  let i := (d-p%d)%d
  have b : i < d := Nat.mod_lt _ e
  have u := Nat.mod_add_div p d
  have v := Nat.mod_lt p e
  by_cases g : p%d = 0
  · exact ⟨0,p/d,e,by omega⟩
  · refine ⟨i,p/d+1,b,?_⟩
    rw [Nat.mul_succ]
    unfold i
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

end FrontierResearch.SingleWordPhase
