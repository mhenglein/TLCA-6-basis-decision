import FrontierResearch.SingleFront

/-! Choose the trim count by division. The first designated slot is the last p in the final initial cell. Its successor is a padded U up to β, and v follows B places later. -/
namespace FrontierResearch.SingleBackSlots
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SinglePanel SingleInitial

def index (s : Spec) := (s.J-1)*H s + s.J*M s
def trimCount (s : Spec) := index s / s.J
def offset (s : Spec) := index s % s.J
def sizeR (s : Spec) := s.J*H s+H s+s.R - s.J*trimCount s + trimCount s*s.R
def coeff (s : Spec) (x : Nat) := pad x (op s)
def w (s : Spec) (x : Nat) := coeff s (x + if s.m = 1 then 1 else 0)

def R (s : Spec) (p v : T 1) (x : Nat) :=
  trim s (trimCount s) (wrap s (cell s p (w s x)) (cell s v k))

def raw (s : Spec) (p v : T 1) (x : Nat) :=
  blocks (panel s p (w s x)) s.J ++ panel s v k ++ copies (cell s p (w s x)) s.R

def slots (s : Spec) (p v : T 1) (x : Nat) :=
  cropped s (trimCount s) (raw s p v x)

theorem old (s : Spec) (x : Nat) : ok s (coeff s x) := SingleSeries.old_pad _ (old_u _)

theorem closed (s : Spec) {p v : T 1} (a : ok s p) (b : ok s v) (x : Nat) : ok s (R s p v x) :=
  oldTrim s _ (SingleMany.old_call (built s a (old s _)) (built s b (old_k _)))

theorem eqn (s : Spec) : s.J * trimCount s + offset s = index s := by
  rw [Nat.add_comm]
  exact Nat.mod_add_div _ _

theorem topIndex (s : Spec) : index s + B s = s.J*H s := by
  rw [index,Nat.add_assoc,show s.J*M s+B s = H s from rfl,← Nat.succ_mul,Nat.succ_eq_add_one,
    Nat.sub_add_cancel s.one]

theorem bound (s : Spec) : offset s+B s+3 ≤ sizeR s := by
  have j := eqn s
  have t := topIndex s
  have p := s.two
  have q : 3 ≤ H s := by have := three s; unfold H B; omega
  unfold sizeR
  omega

theorem widthRaw (s : Spec) (p v : T 1) (x : Nat) :
    (raw s p v x).length = s.J*H s+H s+s.R := by
  rw [raw,List.length_append,List.length_append,SingleList.width,sizePanel,sizePanel,size]

theorem width (s : Spec) (p v : T 1) (x : Nat) : (slots s p v x).length = sizeR s := by
  rw [slots,cropLength,widthRaw,sizeR]

theorem write (s : Spec) (p v : T 1) (x : Nat) : Writes (R s p v x) (slots s p v x) := by
  have e : s.J*trimCount s ≤ (raw s p v x).length := by
    have := topIndex s
    have := eqn s
    rw [widthRaw]
    omega
  exact crop s (SingleGrid.pair s.toCounts s.m (cellWrite _ _ _) (cellWrite _ _ _)) e

theorem hitP (s : Spec) (p v : T 1) (x : Nat) : Hit (slots s p v x) (offset s) p := by
  have t := s.two
  have g := SinglePanel.back s p (w s x) (s.J*M s) (Nat.le_refl _) (by omega)
  exact cropHit s (right _ (right _ (repLast s.J g s.one (m := index s) (by rw [sizePanel,index])))) (eqn s)

theorem hitV (s : Spec) (p v : T 1) (x : Nat) : Hit (slots s p v x) (offset s + B s) v := by
  have v1 := left (blocks (panel s p (w s x)) s.J) (top s v k) (m := s.J*H s)
    (by rw [SingleList.width,sizePanel,Nat.add_zero])
  exact cropHit s (right _ v1) (by rw [← Nat.add_assoc,eqn,topIndex])

theorem convertIter (s : Spec) (x : Nat) (t : T 1) :
    Conv (iter (coeff s (x+1)) t s.J) (coeff s x) := by
  have h := SingleSeries.iter_succ (coeff s (x+1)) t (s.J-1)
  rw [Nat.sub_add_cancel s.one] at h
  rw [h]
  exact k_two _ _

theorem successor (s : Spec) (p : T 1) (x : Nat) : ∃ a, Hit (side s p (w s x)) 0 a ∧
    Conv a (coeff s x) := by
  have j := s.pos
  rw [side]
  by_cases e : s.m = 1
  · rw [w,if_pos e,e]
    exact ⟨_,right _ (head _ _),convertIter _ _ _⟩
  · rw [w,if_neg e]
    exact ⟨_,right _ (right _ (SingleSpot.constant _ (by omega))),.refl _⟩

theorem hitW (s : Spec) (p v : T 1) (x : Nat) : ∃ a,
    Hit (slots s p v x) (offset s+1) a ∧ Conv a (coeff s x) := by
  obtain ⟨a,j,g⟩ := successor s p x
  have z : Hit (panel s p (w s x)) (s.J*M s+1) a :=
    left _ j (by rw [widthArgs,Nat.add_zero])
  have r := repLast s.J z s.one (m := index s+1) (by rw [sizePanel,index,Nat.add_assoc])
  exact ⟨a,cropHit s (right _ (right _ r)) (by rw [← Nat.add_assoc,eqn]),g⟩

end FrontierResearch.SingleBackSlots
