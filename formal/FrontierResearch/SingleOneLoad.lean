import FrontierResearch.SingleOneTail

/-! One trigger exposes a list beginning with the coefficient. A terminal LD provides the trigger internally and ends the resulting list in the same coefficient. -/
namespace FrontierResearch.SingleOneLoad
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleSeries (list)
open SingleMany (more operands)

theorem first (h : s.m = 1) (p x y : T n) :
    Added (x ⬝ p) (M s) (U s ⬝ p ⬝ x ⬝ y) := by
  have e := act s p x y
  rw [h] at e
  rw [show M s=1+R s by unfold M R;omega]
  exact before (more (.push (.same (.refl _)) (.refl _)) p _) e

theorem stock (h : s.m = 1) (w : Word) (p x y : T n) :
    Added (x ⬝ p) (load s w) (spell (U s ⬝ p) x w ⬝ y) := by
  induction w generalizing y with
  | start => rw [load,lefts,rights,Nat.one_mul];exact first h _ _ _
  | L w ih =>
    rw [load,lefts,rights,Nat.succ_mul,Nat.add_right_comm]
    exact merge (ih p) (first h _ _ _)
  | D w ih => exact .push (ih _) (.refl _)

theorem full (h : s.m = 1) (w : Word) (p x y : T n) :
    Added x (load s w+1) (spell (U s ⬝ p) x w ⬝ y) := by
  rw [Nat.add_comm]
  exact merge (.push (.same (.refl _)) (.refl _)) (stock h _ _ _ _)

theorem endL (h : s.m = 1) (w : Word) (p x y : T n) :
    ∃ t, Added x (load s (.L w)) t ∧ Conv (spell (U s ⬝ p) x (.L w) ⬝ y) (t ⬝ p) := by
  have e := act s p (spell (U s ⬝ p) x w) y
  rw [h] at e
  rw [show load s (.L w)=load s w+1+1+s.r by
    unfold load;rw [lefts,rights,Nat.succ_mul];unfold M;omega]
  exact ⟨_,more (.push (full h w p x p) (.refl _)) _ _,e⟩

def C (s : Spec) := load s s.w

theorem enough (h : s.m = 1) (w : Word) : 2 ≤ load s w := by
  have b := Nat.le_mul_of_pos_left (M s) (positive w)
  unfold load M at *
  omega

theorem noTrigger (h : s.m = 1) (e : s.w = .D (.L w)) (p x : T n) :
    Added (x ⬝ p) (C s-1) (spell (U s ⬝ p) x s.w) := by
  rw [C,e,show load s (.D (.L w))=load s (.L w)+1 from rfl]
  exact stock h _ _ _ _

theorem endD (h : s.m = 1) (e : s.w = .D (.L w)) (p x : T n) :
    ∃ t, Added x (C s-1) t ∧ Conv (spell (U s ⬝ p) x s.w) (t ⬝ p) := by
  rw [C,e,show load s (.D (.L w))=load s (.L w)+1 from rfl]
  exact endL h _ _ _ _

end FrontierResearch.SingleOneLoad
