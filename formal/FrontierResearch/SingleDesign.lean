import FrontierResearch.SingleDispatch

/-! Choose the coefficients once. The auxiliary appender A deliberately omits p. The term returned by f f can therefore use A without a recursive definition. -/
namespace FrontierResearch.SingleDesign
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleLayout SingleDispatch
open SingleBackSlots (coeff)

def countK (s : Spec) :=
  if s.m = 1 then s.J*n s + 2*s.R-1
  else if s.m = 2 then (s.J+1)*n s + s.R-2
  else s.J*n s + h s + s.R-2

def countU (s : Spec) := countK s + M s + SingleFront.alpha s
def countV (s : Spec) := h s + n s + 2*M s - 2

def x (s : Spec) := eraseN s (countK s)
def y (s : Spec) := eraseN s (countU s)
def c (s : Spec) := selector s (y s)
def b (s : Spec) := coeff s (if s.m = 1 ∧ s.J = 1 then countK s + M s else n s+2*M s-3)
def v (s : Spec) := coeff s (eraseN s (countV s))
def other (s : Spec) := coeff s (n s+h s+B s-2)

def A (s : Spec) := L s (other s) k k k (x s) (y s)
def alt (s : Spec) := slots s (other s) k k k (x s) (y s)
def out (s : Spec) :=
  if s.m = 1 then coeff s (s.R-2)
  else if s.m = 2 then coeff s (2*s.R+1)
  else pad (s.m-3) (A s)
def p (s : Spec) := pad (eraseN s (2*n s-1)+1) (out s)

def main (s : Spec) := L s (c s) (b s) (p s) (v s) (x s) (y s)
def list (s : Spec) := slots s (c s) (b s) (p s) (v s) (x s) (y s)
def dataList (s : Spec) (z : T 1) := SingleAccumulator.payload s (list s) (main s) z

theorem wA (s : Spec) : Writes (A s) (alt s) := write _ _ _ _ _ _ _
theorem wMain (s : Spec) : Writes (main s) (list s) := write _ _ _ _ _ _ _
theorem layoutA (s : Spec) : Layout s (other s) k k k (x s) (y s) (alt s) := provide _ _ _ _ _ _ _
theorem layout (s : Spec) : Layout s (c s) (b s) (p s) (v s) (x s) (y s) (list s) := provide _ _ _ _ _ _ _

theorem oldA (s : Spec) : ok s (A s) :=
  closed s (SingleBackSlots.old _ _) (old_k _) (old_k _) (old_k _) _ _

theorem oldOut (s : Spec) : ok s (out s) := by
  unfold out
  split
  · exact SingleBackSlots.old _ _
  · split
    · exact SingleBackSlots.old _ _
    · exact SingleSeries.old_pad _ (oldA _)

theorem oldMain (s : Spec) : ok s (main s) :=
  closed s (known s _) (SingleBackSlots.old _ _) (SingleSeries.old_pad _ (oldOut s))
    (SingleBackSlots.old _ _) _ _

theorem size (s : Spec) (z : T 1) : (dataList s z).length = n s := by
  rw [dataList,SingleAccumulator.sizeS,(layout s).width,n]

theorem inFirst (s : Spec) (z : T 1) {i : Nat} {a : T 1} (u : SingleSpot.Hit (list s) i a) :
    SingleSpot.Hit (dataList s z) i a :=
  SingleSpot.right _ (SingleSpot.right _ (SingleSpot.rep s.J u s.one))

theorem front (s : Spec) (z : T 1) : SingleFront.Front s (c s) (b s) (dataList s z) :=
  SingleFront.move (layout s).head (fun _ _ q => inFirst s z q)

theorem late (s : Spec) (z : T 1) :
    SingleSpot.Hit (dataList s z) (n s + loc s - h s) (v s) := by
  have u : (s.J-1)*h s + h s = s.J*h s := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel s.one]
  refine SingleSpot.right _ (SingleSpot.right _ (SingleSpot.repLast _ (layout s).init s.one ?_))
  rw [(layout s).width,n,SingleAccumulator.N]
  omega

theorem gap (s : Spec) : skipN s+3 ≤ 2*n s-1 ∧ skipN s+3 ≤ countV s := by
  have := trim s
  have := hi s
  have := area s
  have := three s
  unfold countV
  exact ⟨by omega,by omega⟩

theorem gapK (s : Spec) (u : ¬ SingleBands.Short s) : skipN s+3 ≤ countK s := by
  have := trim s
  have := hi s
  have := area s
  have := three s
  have := rise s (n s)
  have := s.two
  have := s.one
  unfold countK
  split
  next e =>
    have q : 2 ≤ s.J := by
      by_cases j : s.J = 1
      · exact False.elim (u ⟨e,j⟩)
      · omega
    have z : 2*n s ≤ s.J*n s := Nat.mul_le_mul_right _ q
    omega
  next =>
    split
    · rw [Nat.succ_mul]; omega
    · omega

end FrontierResearch.SingleDesign
