import FrontierResearch.SingleSoloForm

/-! The live layers of C049 in the presence of a deeper terminal tree. -/
namespace FrontierResearch.SingleSoloLayer
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open SingleShadowSquare (node square)
open TriadRows (gr kr hole)
open SingleSoloForm

inductive Layer (H : Nat) : Raw → Prop
  | step {p q} : Step (rule H) p q → Layer H q → Layer H p
  | k {t} : Live (rule H) (.k ⋄ t) → Layer H (.k ⋄ t)
  | u {t} : Live (rule H) (.u ⋄ t) → Layer H (.u ⋄ t)
  | pair {a b} : Live (rule H) (.u ⋄ a ⋄ b) → Layer H a → Layer H (.u ⋄ a ⋄ b)

variable {H h n i j k m : Nat} {a b p q t x y z : Raw} {e s r : List Raw}

theorem live (p : Layer H t) : Live (rule H) t := by
  induction p with
  | step s v ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,SingleFollow.push s h⟩
  | k h | u h | pair h => exact h

theorem next (d : Step (rule H) p q) (v : Layer H p) : Layer H q := by
  cases v with
  | step s w => cases SingleSuffix.unique d s; exact w
  | k => exact (stuckK d).elim
  | u => exact (nu d).elim
  | pair => exact (stuckU d).elim

theorem part (v : Layer H (.u ⋄ a ⋄ b)) : Layer H a := by
  cases v with
  | step s => exact (stuckU s).elim
  | pair _ h => exact h

theorem notK (v : Layer H .k) : False := by cases v with | step s => cases s

theorem notU (v : Layer H .u) : False := by cases v with | step s => cases s

end FrontierResearch.SingleSoloLayer
