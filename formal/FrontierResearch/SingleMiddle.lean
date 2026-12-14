import FrontierResearch.SingleBackSlots

/-! The U-control slot is located by its distance from the right of the middle panel. It is either a padded U or an appender of the known width H. -/
namespace FrontierResearch.SingleMiddle
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SinglePanel
open SingleBackSlots (coeff offset)

def distance (s : Spec) := M s + SingleFront.alpha s - (offset s+1)
def place (s : Spec) := B s - distance s
def a (s : Spec) (y : Nat) := coeff s (y + if place s = s.m then 1 else 0)
def E (s : Spec) := cell s k k
def P (s : Spec) (y : Nat) := wrap s (E s) (op s ⬝ a s y)
def endList (s : Spec) (y : Nat) :=
  add s (a s y) (E s) ++ copies (E s) (s.R-1)
def slots (s : Spec) (y : Nat) := blocks (panel s k k) s.J ++ endList s y
def sizeP (s : Spec) := s.J*H s+B s

def Useful (s : Spec) (y : Nat) (p : T 1) :=
  Conv p (coeff s y) ∨ ∃ l : Terms, Writes p l ∧ l.length = H s

theorem bounds (s : Spec) : 1 ≤ distance s ∧ distance s ≤ M s ∧
    distance s + offset s+1 = M s + SingleFront.alpha s ∧
    place s + distance s = B s ∧ place s < B s := by
  have t := Nat.mod_lt (SingleBackSlots.index s) s.one
  have e : offset s < s.J := t
  have i := s.le
  have j := s.pos
  have n : SingleFront.alpha s ≤ 1 := by unfold SingleFront.alpha; split <;> decide
  unfold place distance B M
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem closed (s : Spec) (y : Nat) : ok s (P s y) :=
  SingleMany.old_call (built s (old_k _) (old_k _)) (old_ap (old_u _) (SingleBackSlots.old s _))

theorem write (s : Spec) (y : Nat) : Writes (P s y) (slots s y) := by
  intro x
  have w := SingleGrid.run s.toCounts s.m (E s) (op s ⬝ a s y) x
  rw [SingleGrid.first,app] at w
  rw [slots,endList,append,append]
  have v := SingleGrid.step s.toCounts s.m (a s y) (iter (E s) x s.J) (E s)
  exact w.trans (lift (v.trans (lift (times (cellWrite s k k) _ _) _)) _)

theorem width (s : Spec) (y : Nat) : (slots s y).length = sizeP s := by
  have := s.two
  rw [slots,endList,List.length_append,SingleList.width,sizePanel,List.length_append,sum,size,
    sizeP,B]
  omega

theorem atEnd (s : Spec) (y : Nat) :
    ∃ p, Hit (endList s y) (place s) p ∧ Useful s y p := by
  have q := bounds s
  have m : M s = s.m+s.R := rfl
  have b : B s = M s+s.R := rfl
  by_cases u : place s = s.m
  · refine ⟨iter (a s y) (E s) s.J,?_,.inl ?_⟩
    · unfold endList add
      exact right _ (left _ (head _ _) (by rw [size,Nat.add_zero,u]))
    · rw [a,if_pos u]
      exact SingleBackSlots.convertIter s y _
  by_cases i : place s < s.m
  · exact ⟨a s y,right _ (right _ (SingleSpot.constant _ i)),.inl (by rw [a,if_neg u];exact .refl _)⟩
  by_cases j : place s ≤ M s
  · refine ⟨a s y,?_,.inl (by rw [a,if_neg u];exact .refl _)⟩
    apply right
    exact left (copies (a s y) s.m)
      (following _ (SingleSpot.constant _ (n := place s - s.m-1) (by omega))) (by rw [size];omega)
  · exact ⟨E s,left (add s (a s y) (E s)) (SingleSpot.constant _ (n := place s-M s-1) (by omega))
      (by rw [sum]; omega),.inr ⟨_,cellWrite s k k,sizePanel s k k⟩⟩

theorem hit (s : Spec) (y : Nat) :
    ∃ p, Hit (slots s y) (sizeP s - distance s) p ∧ Useful s y p := by
  obtain ⟨p,q,f⟩ := atEnd s y
  have := bounds s
  exact ⟨p,left _ q (by rw [SingleList.width,sizePanel,sizeP];omega),f⟩

end FrontierResearch.SingleMiddle
