import FrontierResearch.SingleLeading

/-! A term whose application to itself returns a padded U.
Here m is the actual number of leading copies and J = R = 1. -/
namespace FrontierResearch.SingleRoll
open T SingleWire SingleLength SingleSeries
open SingleMany (carry more first)

abbrev U (m : Nat) := u (n := 1) (rule m 1)
abbrev W (m : Nat) := call (n := 1) m 1
abbrev Known (m : Nat) := Old (n := 0) (rule m 1)
def c (m : Nat) := pad (5*m+3) (U m)
def L (m : Nat) := W m k (U m ⬝ c m)
def g (m : Nat) := U m ⬝ pad (2*m+2) k
def t (m : Nat) (y : T 1) := W m (L m) (U m ⬝ y)
def F (m : Nat) (y : T 1) := U m ⬝ t m y

theorem oldL (m : Nat) : Known m (L m) :=
  old_call (old_k _) (old_ap (old_u _) (old_pad _ (old_u _)))

theorem oldg (m : Nat) : Known m (g m) :=
  old_ap (old_u _) (old_pad _ (old_k _))

variable {m : Nat}

theorem slots (lo : 2 ≤ m) (z : T 1) : Added (z ⬝ c m) m (L m ⬝ z) := by
  have h := (run m 1 k (U m ⬝ c m) z).trans (act m 1 (c m) (k ⬝ z) k)
  have e : Added (z ⬝ c m) (m-2) (list (k ⬝ z) (c m) m) := by
    rw [show list (k ⬝ z) (c m) m = list (k ⬝ z) (c m) (m-2+1+1) from by
      rw [show m-2+1+1 = m by omega],first,first]
    exact SingleTail.shift (.ap (k_two z _) (.refl _)) (SingleMany.operands _ _ _)
  have a := Added.push (Added.push e (.refl _)) h
  rw [show m-2+1+1 = m by omega] at a
  exact a

theorem open_t (m : Nat) (y z : T 1) : Conv (t m y ⬝ z)
    (list (L m ⬝ z) y m ⬝ (y ⬝ L m) ⬝ y) :=
  (run m 1 (L m) (U m ⬝ y) z).trans (act m 1 y (L m ⬝ z) (L m))

theorem tail (lo : 2 ≤ m) (y z : T 1) : Added (z ⬝ c m) (2*m+2) (t m y ⬝ z) := by
  rw [show 2*m+2 = m+m+1+1 by omega]
  exact .push (.push (more (slots lo z) _ _) (.refl _)) (open_t m y z)

theorem full (lo : 2 ≤ m) (y z : T 1) : Added z (2*m+3) (t m y ⬝ z) := by
  rw [show 2*m+3 = 1+(2*m+2) by omega]
  exact merge (.push (.same (.refl _)) (.refl _)) (tail lo _ _)

theorem self (lo : 2 ≤ m) (y : T 1) :
    Conv (t m y ⬝ t m y) (pad (m-2) (U m)) := by
  have h := merge (full lo y (c m)) (tail lo y (t m y))
  unfold c at h
  rw [show 5*m+3 = 2*m+3+(2*m+2)+(m-2) by omega] at h
  exact remove _ _ h

theorem read (lo : 2 ≤ m) (y : T 1) :
    Conv (t m y ⬝ pad (2*m+2) k) (k ⬝ y) := by
  let a : T 1 := pad (2*m+2) k
  have p : Added a (m+1) (L m ⬝ a) := by
    rw [Nat.add_comm]
    exact merge (.push (.same (.refl _)) (.refl _)) (slots lo _)
  have e : Added a (m+1+m+1) (list (L m ⬝ a) y m ⬝ (y ⬝ L m)) :=
    .push (more p _ _) (.refl _)
  rw [show m+1+m+1 = 2*m+2 by omega] at e
  exact (open_t m y a).trans (.ap (remove _ 0 e) (.refl _))

theorem reset (lo : 3 ≤ m) (y z : T 1) : Conv (F m y ⬝ k ⬝ z) (F m y) := by
  let a := t m y
  have e : Conv (list k a (m-3+1+1+1) ⬝ (a ⬝ z)) (U m) := by
    rw [first,first,first]
    have b := (Conv.ap (k_two a a) (.refl a)).trans (self (m := m) (by omega) y)
    have d := Added.push (SingleTail.shift b (SingleMany.operands _ a (m-3))) (.refl _)
      (a := a ⬝ z)
    rw [show m-3+1 = m-2 by omega] at d
    exact SingleTail.finish d
  rw [show m-3+1+1+1 = m by omega] at e
  exact (act m 1 a k z).trans (.ap e (.refl _))

theorem receive (lo : 2 ≤ m) (y b z : T 1) :
    let a := t m y
    Added (a ⬝ b) (2*m) (list (U m ⬝ b) a m ⬝ (a ⬝ z)) := by
  dsimp only
  let a := t m y
  have e : Added (a ⬝ b) (m-1+1+1) (U m ⬝ b ⬝ a ⬝ a) := by
    have h := act m 1 b a a
    rw [show list a b m = list a b (m-1+1) from by rw [show m-1+1 = m by omega],first] at h
    exact .push (.push (SingleMany.operands _ _ _) (.refl _)) h
  have v := Added.push (more e a (m-2)) (.refl _) (a := a ⬝ z)
  rw [show m-1+1+1+(m-2)+1 = 2*m by omega] at v
  rw [← first,← first,show m-2+1+1 = m by omega] at v
  exact v

theorem begin_pair (lo : 2 ≤ m) (y z : T 1) :
    Conv (F m y ⬝ (U m ⬝ L m) ⬝ z) (F m y) := by
  have e : Added (c m) (m+1) (L m ⬝ c m) := by
    rw [Nat.add_comm]
    exact merge (.push (.same (.refl _)) (.refl _)) (slots lo _)
  have h := merge (merge e (tail lo y (L m))) (receive lo y (L m) z)
  rw [show m+1+(2*m+2)+2*m = 5*m+3 by omega] at h
  exact (act m 1 (t m y) (U m ⬝ L m) z).trans (.ap (SingleTail.finish h) (.refl _))

def Y (m : Nat) (x : T 1) := pad (3*m+2) (g m ⬝ x)

theorem exit_pair (lo : 2 ≤ m) (x z : T 1) :
    Conv (F m (Y m x) ⬝ g m ⬝ z) (pad (m+2) (g m ⬝ x)) := by
  let y := Y m x
  have a := SingleTail.shift (read lo y) (receive lo y (pad (2*m+2) k) z)
  have h := Added.push a (act m 1 (t m y) (g m) z)
  change Added (pad (3*m+3) (g m ⬝ x)) _ _ at h
  rw [show 3*m+3 = 2*m+1+(m+2) by omega] at h
  exact remove _ _ h

theorem final_slots (m : Nat) (x z : T 1) : Added x (m+2) (g m ⬝ x ⬝ z) :=
  .push (.push (SingleMany.operands _ _ _) (.refl _)) (act m 1 (pad (2*m+2) k) x z)

end FrontierResearch.SingleRoll
