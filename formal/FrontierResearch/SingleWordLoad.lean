import FrontierResearch.SingleWordStock

/-! Count the operands from a word with coefficient U p. The first two and the last serve different purposes. -/
namespace FrontierResearch.SingleWordLoad
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U pair N)
open SingleMany (more first)
variable {s : Spec}

def load (s : Spec) (w : Word) := lefts w*M s+rights w

theorem pos (h : 2 ≤ s.m) (w : Word) : 3 ≤ load s w := by
  have e := Nat.le_mul_of_pos_left (M s) (positive w)
  unfold load
  unfold M at *
  omega

theorem prefixTwo (h : 2 ≤ s.m) (w : Word) (x p y : T n) :
    Added (x ⬝ p ⬝ p) (load s w-1) (spell (U s ⬝ p) x w ⬝ y) := by
  induction w generalizing y with
  | start =>
    rw [load,lefts,rights,Nat.one_mul,show M s+0-1=N s by unfold M N;omega]
    exact pair h p x y
  | L w ih =>
    have f := merge (Added.push (ih p) (.refl _) :
      Added _ (load s w-1+1) (spell (U s ⬝ p) x w ⬝ p ⬝ p))
      (pair h p _ y)
    have v := pos h w
    rw [show load s (.L w)-1 = load s w-1+1+N s by
      unfold load at *;rw [lefts,rights,Nat.succ_mul]; unfold M N at *;omega]
    exact f
  | D w ih =>
    have v := pos h w
    rw [show load s (.D w)-1 = load s w-1+1 by unfold load at *;rw [lefts,rights];omega]
    exact .push (ih _) (.refl _)

theorem stock (h : 2 ≤ s.m) (w : Word) (x p y : T n) :
    Added x (load s w+1) (spell (U s ⬝ p) x w ⬝ y) := by
  have v := pos h w
  rw [show load s w+1 = 2+(load s w-1) by omega]
  exact merge (SingleWordStock.two _ _ _) (prefixTwo h _ _ _ _)

theorem last (h : 2 ≤ s.m) (w : Word) (x p y : T n) :
    ∃ t, Added x (load s (.L w)) t ∧ Conv (spell (U s ⬝ p) x (.L w) ⬝ y) (t ⬝ p) := by
  rw [show load s (.L w) = load s w+1+s.m+s.r by
    unfold load;rw [lefts,rights,Nat.succ_mul];unfold M;omega]
  exact ⟨_,more (extend (stock h w x p) s.m p (spell p y s.w)) p s.r,
    act s p (spell (U s ⬝ p) x w) y⟩

def finish (w : Word) : Nat → Word
  | 0 => .D (.D w)
  | j+1 => .L (finish w j)

theorem final (s : Spec) (w : Word) (j : Nat) (x : T n) :
    spell (U s) x (finish w j) = iter (U s) (SingleWordStock.sigma s w x) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun a => U s ⬝ a) ih

theorem two (w : Word) (j : Nat) : 2 ≤ lefts (finish w (j+1)) :=
  Nat.succ_le_succ (positive _)

end FrontierResearch.SingleWordLoad
