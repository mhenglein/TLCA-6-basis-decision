import FrontierResearch.SingleMiddle

/-! The list length and all designated positions are independent of the chosen closed coefficients. -/
namespace FrontierResearch.SingleLayout
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleMiddle
open SingleBackSlots (offset sizeR)
open SingleFront (alpha sizeQ Front)

def h (s : Spec) := s.J*sizeQ s + (s.J*sizeP s+sizeR s+s.R) + s.R
def loc (s : Spec) := s.J*sizeQ s + (s.J*sizeP s+offset s)
def prior (s : Spec) := loc s + 1 - (M s + alpha s)
def n (s : Spec) := SingleAccumulator.N s (h s)

def L (s : Spec) (c b p v : T 1) (x y : Nat) :=
  wrap s (SingleFront.Q s c b) (wrap s (P s y) (SingleBackSlots.R s p v x))

def slots (s : Spec) (c b p v : T 1) (x y : Nat) :=
  blocks (SingleFront.slots s c b) s.J ++
    (blocks (SingleMiddle.slots s y) s.J ++ SingleBackSlots.slots s p v x ++ copies (P s y) s.R) ++
      copies (SingleFront.Q s c b) s.R

structure Layout (s : Spec) (c b p v : T 1) (x y : Nat) (l : Terms) : Prop where
  width : l.length = h s
  head : Front s c b l
  tt : Hit l (loc s) p
  init : Hit l (loc s+B s) v
  pickK : ∃ a, Hit l (loc s+1) a ∧ Conv a (SingleBackSlots.coeff s x)
  pickU : ∃ a, Hit l (prior s) a ∧ Useful s y a

theorem lo (s : Spec) : M s + alpha s + 2 ≤ loc s := by
  have a : alpha s ≤ 1 := by unfold alpha;split <;> decide
  have b := rise s (sizeP s)
  have t : sizeP s = s.J*H s+B s := rfl
  have r := s.two
  have u : B s = M s+s.R := rfl
  have v : 1 ≤ H s := by unfold H; omega
  have := rise s (H s)
  unfold loc
  omega

theorem hi (s : Spec) : loc s+B s+3 ≤ h s := by
  have := SingleBackSlots.bound s
  unfold loc h
  omega

theorem area (s : Spec) : h s+B s ≤ n s := by
  have := rise s (h s)
  unfold n SingleAccumulator.N
  omega

theorem index (s : Spec) : prior s + (M s+alpha s) = loc s+1 := by
  have := lo s
  unfold prior
  omega

theorem write (s : Spec) (c b p v : T 1) (x y : Nat) :
    Writes (L s c b p v x y) (slots s c b p v x y) :=
  SingleGrid.pair s.toCounts s.m (SingleFront.write _ _ _)
    (SingleGrid.pair s.toCounts s.m (SingleMiddle.write _ _) (SingleBackSlots.write _ _ _ _))

theorem closed (s : Spec) {c b p v : T 1} (o : ok s c) (e : ok s b) (u : ok s p)
    (a : ok s v) (x y : Nat) : ok s (L s c b p v x y) :=
  SingleMany.old_call (SingleFront.closed s o e)
    (SingleMany.old_call (SingleMiddle.closed s y) (SingleBackSlots.closed s u a x))

theorem width (s : Spec) (c b p v : T 1) (x y : Nat) : (slots s c b p v x y).length = h s := by
  simp only [slots,List.length_append,SingleList.width,SingleFront.width,SingleMiddle.width,
    SingleBackSlots.width,size,h]

theorem liftR (s : Spec) (c b p v : T 1) (x y : Nat) {a : T 1} {j d : Nat}
    (w : Hit (SingleBackSlots.slots s p v x) j a) (e : d = s.J*sizeQ s + (s.J*sizeP s+j)) :
    Hit (slots s c b p v x y) d a := by
  apply right
  exact left _ (right _ (left _ w (m := s.J*sizeP s+j)
    (by rw [SingleList.width,SingleMiddle.width]))) (by rw [SingleList.width,SingleFront.width,e])

theorem liftP (s : Spec) (c b p v : T 1) (x y : Nat) {a : T 1}
    (w : Hit (SingleMiddle.slots s y) (sizeP s-distance s) a) :
    Hit (slots s c b p v x y) (prior s) a := by
  have t := bounds s
  have d : M s ≤ sizeP s := by unfold sizeP B;omega
  have e : (s.J-1)*sizeP s+sizeP s = s.J*sizeP s := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel s.one]
  have u := repLast s.J w s.one (m := s.J*sizeP s-distance s)
    (by rw [SingleMiddle.width]; omega)
  apply right
  refine left _ (right _ (right _ u)) ?_
  have i := index s
  unfold loc at i
  rw [SingleList.width,SingleFront.width]
  omega

theorem provide (s : Spec) (c b p v : T 1) (x y : Nat) :
    Layout s c b p v x y (slots s c b p v x y) := by
  obtain ⟨a,i,j⟩ := SingleMiddle.hit s y
  obtain ⟨b1,f,g⟩ := SingleBackSlots.hitW s p v x
  refine ⟨width _ _ _ _ _ _ _,?_,liftR _ _ _ _ _ _ _ (SingleBackSlots.hitP _ _ _ _) rfl,
    liftR _ _ _ _ _ _ _ (SingleBackSlots.hitV _ _ _ _) (by unfold loc;omega),
    ⟨b1,liftR _ _ _ _ _ _ _ f (by unfold loc;omega),g⟩,⟨a,liftP _ _ _ _ _ _ _ i,j⟩⟩
  exact SingleFront.move (SingleFront.ready s c b) (fun _ _ r => right _ (right _ (rep _ r s.one)))

end FrontierResearch.SingleLayout
