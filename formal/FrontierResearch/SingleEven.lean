import FrontierResearch.SingleRoll

/-! The reversed list starts with U L and then even blocks of K.
The boundary U is the second operand of a resetting pair. -/
namespace FrontierResearch.SingleEven
open T SingleWire SingleLength SingleSeries SingleRoll
open SingleMany (carry first)
open SingleNet (Action)
open LastBlock (basis)

def pre (m : Nat) (b : T 1) : Nat → T 1
  | 0 => b
  | i+1 => W m k (pre m b i)

def top (m : Nat) := W m (U m ⬝ L m) (W m (U m) k)
def mid (m : Nat) := W m (U m) (pre m (top m) m)
def program (m : Nat) := W m (g m) (pre m (mid m) (3*m+2))

variable {m : Nat}

theorem old_pre {b : T 1} (h : Known m b) (i : Nat) : Known m (pre m b i) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact old_call (old_k _) ih

theorem known (m : Nat) : Known m (program m) := by
  have h : Known m (top m) :=
    old_call (old_ap (old_u _) (oldL _)) (old_call (old_u _) (old_k _))
  exact old_call (oldg _) (old_pre (old_call (old_u _) (old_pre h _)) _)

theorem unfold_pre (m : Nat) (b x : T 1) (i : Nat) :
    Conv (pre m b i ⬝ x) (list (b ⬝ pad i x) k i) := by
  induction i generalizing x with
  | zero => exact .refl _
  | succ i ih =>
    rw [show pad (i+1) x = pad i (k ⬝ x) from pad_add i 1 x]
    exact (run m 1 k _ x).trans (.ap (ih _) (.refl _))

theorem start (m : Nat) (y : T 1) :
    Conv (top m ⬝ pad m (U m ⬝ y)) (F m y ⬝ (U m ⬝ L m)) := by
  let a := U m ⬝ L m
  have h := (run m 1 (U m) k (a ⬝ pad m (U m ⬝ y))).trans (k_two _ _)
  exact (run m 1 a _ _).trans (.ap h (.refl _))

theorem pairs (lo : 3 ≤ m) (y : T 1) (i : Nat) :
    Conv (list (F m y) k (2*i)) (F m y) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (Conv.ap (.ap ih (.refl k)) (.refl k)).trans (reset lo _ _)

theorem middle (lo : 4 ≤ m) (e : m % 2 = 0) (y : T 1) :
    Conv (mid m ⬝ y) (F m y) := by
  let a := U m ⬝ L m
  have v := (unfold_pre m (top m) (U m ⬝ y) m).trans (carry (start m y) k m)
  rw [show list (F m y ⬝ a) k m = list (F m y ⬝ a) k (2*(m/2-1)+1+1) from by
    rw [show 2*(m/2-1)+1+1 = m by omega],first] at v
  have z := (carry (begin_pair (m := m) (by omega) y k) k (2*(m/2-1))).trans
    (pairs (by omega) y _)
  exact (run m 1 (U m) _ y).trans ((Conv.ap (v.trans (.ap z (.refl _))) (.refl _)).trans
    (reset (by omega) _ _))

theorem action (lo : 4 ≤ m) (e : m % 2 = 0) :
    Action (program m) (m+4) (m+2) := by
  intro x z p
  have h := (unfold_pre m (mid m) (g m ⬝ x) (3*m+2)).trans
    (carry (middle lo e (Y m x)) k (3*m+2))
  have v := pairs (m := m) (by omega) (Y m x) ((3*m+2)/2)
  rw [show 2*((3*m+2)/2) = 3*m+2 by omega] at v
  have b := (run m 1 (g m) (pre m (mid m) (3*m+2)) x).trans
    (.ap (h.trans v) (.refl _))
  cases p with
  | @push _ w _ u q a =>
    obtain ⟨s,d⟩ := strip (SingleTail.shift b q)
    have k := SingleTail.finish (SingleTail.shift (exit_pair (by omega) x s) d)
    exact before (final_slots m x u) (a.trans (.ap k (.refl _)))

theorem complete (lo : 4 ≤ m) (e : m % 2 = 0) : Complete (basis (rule m 1)) := by
  let w := SingleGain.firstKit m 1 0
  have h := SinglePump.project w (known m) (i := m+4) (d := 2)
    (by omega) (by rw [Nat.one_mul]; exact action lo e) (by omega)
  exact (SingleProject.criterion m 0 0).mpr h

end FrontierResearch.SingleEven
