import FrontierResearch.SingleRackProgram

/-! Possible selector widths, with a computable upper bound. Distinct widths differ by at least two. -/
namespace FrontierResearch.SingleFinalWidth
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleOneTail (Route term base)
variable {w : Word} {a0 : Option Word}

def scale (s : Spec) (q : Nat) := J s*q+D s+B s

def level (s : Spec) : Word → Nat
  | .D (.L w) => scale s (level s w)
  | _ => M s

def cap (s : Spec) : Word → Nat
  | .start => M s+1
  | .L w => cap s w
  | .D w => scale s (cap s w)

def index (s : Spec) (j : Nat) := (j-(D s+B s))/J s
def Shape (s : Spec) (j : Nat) :=
  j=M s+1 ∨ (M s ≤ index s j ∧ j=scale s (index s j))

instance (s : Spec) (j : Nat) : Decidable (Shape s j) := by unfold Shape;infer_instance

def Used (s : Spec) (j : Nat) := Shape s j ∧ j ≤ cap s s.w

theorem atLeast (s : Spec) (q : Nat) : q+B s ≤ scale s q := by
  have t : q ≤ J s*q := Nat.le_mul_of_pos_left _ (positive s.w)
  unfold scale
  omega

theorem mono (s : Spec) (h : i ≤ j) : scale s i ≤ scale s j :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (J s) h) _) _

theorem low (s : Spec) (w : Word) : M s ≤ level s w := by
  induction w using level.induct with
  | case1 w ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (atLeast s _))
  | case2 w h => rw [level.eq_2 _ _ h];omega

theorem high (s : Spec) (w : Word) : M s+1 ≤ cap s w := by
  induction w with
  | start => exact Nat.le_refl _
  | L _ ih => exact ih
  | D _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (atLeast s _))

theorem limits (s : Spec) (w : Word) : level s w ≤ cap s w := by
  induction w using level.induct with
  | case1 w ih => exact mono s ih
  | case2 w h => rw [level.eq_2 _ _ h];exact Nat.le_trans (Nat.le_succ _) (high s w)

theorem minShape (s : Spec) (q : Shape s i) : M s+1 ≤ i := by
  rcases q with h|⟨h,e⟩
  · omega
  have := atLeast s (index s i)
  unfold B R at *
  omega

theorem gap (v : Data s) (h : Shape s i) (e : Shape s j) (g : i<j) :
    i+2 ≤ j := by
  obtain ⟨u,_⟩ := SingleOneTail.count v.hasD v.route
  change 2 ≤ J s at u
  rcases e with r|⟨b,r⟩
  · have := minShape s h;omega
  rcases h with t|⟨a,t⟩
  · have := atLeast s (index s j)
    unfold B R M at *
    have := v.one
    omega
  have i' : index s i < index s j := by
    by_cases z : index s j ≤ index s i
    · have := mono s z;omega
    omega
  have := mono s (show index s i+1 ≤ index s j from i')
  unfold scale at *
  rw [Nat.mul_succ] at this
  omega

theorem single (s : Spec) : Used s (M s+1) := ⟨.inl rfl,high _ _⟩

theorem mul (s : Spec) (h : cap s (.D (.L w)) ≤ cap s s.w) :
    Used s (scale s (level s w)) := by
  let q := level s w
  have j : 0<J s := positive _
  have t : index s (scale s q)=q := by
    unfold index scale
    rw [Nat.add_assoc,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ j]
  refine ⟨.inr ?_,Nat.le_trans (mono s (limits s w)) h⟩
  change M s ≤ index s (scale s q) ∧ scale s q=scale s (index s (scale s q))
  rw [t]
  exact ⟨low _ _,rfl⟩

end FrontierResearch.SingleFinalWidth
