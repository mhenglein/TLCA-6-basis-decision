import FrontierResearch.SingleWire

/-! If a nonempty set of lengths is closed upwards by p and downwards
by q whenever possible, coprime positive shifts give every length. -/
namespace FrontierResearch.SingleShift

def Period (P : Nat → Prop) (d : Nat) := ∀ n, P (n+d) ↔ P n

theorem increase {P : Nat → Prop} (up : ∀ n, P n → P (n+p)) (t n : Nat) :
    P n → P (n+p*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact fun h => up _ (ih h)

theorem decrease {P : Nat → Prop} (down : ∀ n, P (n+q) → P n) (t n : Nat) :
    P (n+q*t) → P n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact fun h => ih (down _ h)

theorem both {P : Nat → Prop} (up : ∀ n, P n → P (n+(p+1)))
    (down : ∀ n, P (n+(q+1)) → P n) : Period P (p+1) ∧ Period P (q+1) := by
  constructor
  · intro n
    refine ⟨fun h => ?_,up n⟩
    apply decrease down (p+1)
    rw [Nat.mul_comm (q+1),Nat.mul_succ]
    have d := increase up q _ h
    rwa [show n+(p+1)+(p+1)*q = n+((p+1)*q+(p+1)) by omega] at d
  · intro n
    refine ⟨down n,fun h => ?_⟩
    apply decrease down p
    rw [Nat.add_assoc,Nat.add_comm (q+1),← Nat.mul_succ,Nat.mul_comm (q+1)]
    exact increase up (q+1) n h

theorem gcd_period {P : Nat → Prop} (p q : Nat) :
    Period P p → Period P q → Period P (Nat.gcd p q) := by
  induction p,q using Nat.gcd.induction with
  | H0 q => rw [Nat.gcd_zero_left]; exact fun _ h => h
  | H1 p q _ ih =>
    intro a b
    rw [Nat.gcd_rec]
    apply ih _ a
    intro n
    have e : P (n+q%p+p*(q/p)) ↔ P (n+q%p) :=
      ⟨decrease (fun i => (a i).mp) _ _,increase (fun i => (a i).mpr) _ _⟩
    rw [Nat.add_assoc,Nat.mod_add_div] at e
    exact e.symm.trans (b n)

theorem all {P : Nat → Prop} (up : ∀ n, P n → P (n+(p+1)))
    (down : ∀ n, P (n+(q+1)) → P n) (cop : Nat.gcd (q+1) (p+1) = 1)
    (start : P m) (n : Nat) : P n := by
  obtain ⟨a,b⟩ := both up down
  have h := gcd_period _ _ b a
  rw [cop] at h
  have eq (v : Nat) : P v ↔ P 0 := by
    induction v with
    | zero => exact Iff.rfl
    | succ v ih => exact (h v).trans ih
  exact (eq n).mpr ((eq m).mp start)

end FrontierResearch.SingleShift
