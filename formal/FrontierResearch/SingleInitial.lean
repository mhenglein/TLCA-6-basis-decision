import FrontierResearch.SingleSpec

/-! Exact list of arguments produced by (U p)^J. Feeding it to JM erasures leaves just one p. -/
namespace FrontierResearch.SingleInitial
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck

def pre (s : Spec) (p : T 1) : Nat → Terms
  | 0 => copies p s.m
  | d+1 => pre s p d ++ iter p p s.J :: (copies p s.R ++ copies p (s.m-1))

def prefixList (s : Spec) (p : T 1) := pre s p (s.J-1)

def args (s : Spec) (p w : T 1) :=
  prefixList s p ++ iter p w s.J :: copies p s.R

theorem lifted (s : Spec) (p y w : T 1) (i : Nat) :
    Conv (iter (op s ⬝ p) y (i+1) ⬝ w)
      (app y (pre s p i ++ iter p w s.J :: copies p s.R)) := by
  induction i generalizing w with
  | zero => exact SingleGrid.step s.toCounts _ _ _ _
  | succ i ih =>
    have u := SingleGrid.step s.toCounts s.m p (iter (op s ⬝ p) y (i+1)) w
    rw [once p s.pos,List.cons_append,app] at u
    have e := take (ih p) (copies p (s.m-1) ++ iter p w s.J :: copies p s.R)
    rw [pre]
    simp only [List.append_assoc,List.cons_append] at e ⊢
    exact u.trans e

theorem power (s : Spec) (p y w : T 1) :
    Conv (iter (op s ⬝ p) y s.J ⬝ w) (app y (args s p w)) := by
  have u := lifted s p y w (s.J-1)
  rw [Nat.sub_add_cancel s.one] at u
  exact u

theorem length (s : Spec) (p : T 1) (i : Nat) : (pre s p i).length = i*M s+s.m := by
  have a := s.pos
  induction i with
  | zero => rw [pre,size,Nat.zero_mul,Nat.zero_add]
  | succ i ih =>
    rw [pre,List.length_append,List.length_cons,List.length_append,size,size,ih,Nat.succ_mul]
    unfold M
    omega

theorem len (s : Spec) (p : T 1) : (prefixList s p).length + s.R = s.J*M s := by
  rw [prefixList,length,Nat.add_assoc]
  change (s.J-1)*M s + M s = _
  rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel s.one]

theorem widthArgs (s : Spec) (p w : T 1) : (args s p w).length = s.J*M s + 1 := by
  have := len s p
  rw [args,List.length_append,List.length_cons,size]
  omega

theorem begins (s : Spec) (p : T 1) (i : Nat) : ∃ l, pre s p i = copies p s.m ++ l := by
  induction i with
  | zero => exact ⟨[],by rw [List.append_nil];rfl⟩
  | succ i ih =>
    obtain ⟨l,h⟩ := ih
    rw [pre,h,List.append_assoc]
    exact ⟨_,rfl⟩

theorem second (s : Spec) (p : T 1) (i : Nat) :
    ∃ l, pre s p (i+1) = copies p s.m ++ iter p p s.J :: l := by
  induction i with
  | zero => exact ⟨_,rfl⟩
  | succ i ih =>
    obtain ⟨l,h⟩ := ih
    rw [pre,h,List.append_assoc,List.cons_append]
    exact ⟨_,rfl⟩

theorem phase (s : Spec) (p y w : T 1) :
    Conv (iter (op s ⬝ p) (pad (s.J*M s) y) s.J ⬝ w) (y ⬝ p) := by
  refine (power _ _ _ _).trans ?_
  exact leave (keep _ (keepOne _ (many p (Nat.le_trans (by decide) s.two)))) (widthArgs s p w).symm

end FrontierResearch.SingleInitial
