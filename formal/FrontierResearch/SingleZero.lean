import FrontierResearch.SingleClock

/-! A zero loss means the selected block has just one fewer operand
at exposure. Keep enough information to compose two such segments. -/
namespace FrontierResearch.SingleZero
open SingleTrace SinglePass SingleClock

inductive Good (t : Raw) : Raw → List Raw → List Raw → Nat → Prop
  | step {p q e r n} : Move p q → Good t q e r n → Good t p e r (n+1)
  | k {y e} : Good t (.k ⋄ t) (y :: e) e 1
  | u {y z e r n} : Pass y (t ⋄ z) ((z ⋄ z) :: e) r n →
      r.length = e.length → Good t (.u ⋄ t) (y :: z :: e) (z :: r) (n+1)
  | pair {a b y e s r n m} :
      Pass b (a ⋄ y) ((y ⋄ y) :: e) s n → s.length = e.length →
      Good t a (y :: s) r m → Good t (.u ⋄ a ⋄ b) (y :: e) r (n+m+1)

theorem size (v : Good t p e r n) : e.length = r.length+1 := by
  induction v with
  | step _ _ ih => exact ih
  | k => rfl
  | u _ a => simp only [List.length_cons,a]
  | pair _ a _ ih =>
    simp only [List.length_cons] at *
    omega

theorem through (v : Good t p e r n) (h : Active t r j) :
    Active p e (n+j) ∧ Layer p := by
  induction v with
  | step m _ ih =>
    obtain ⟨a,b⟩ := ih h
    rw [Nat.add_right_comm]
    exact ⟨push m a,.step m b⟩
  | @k y e =>
    have a := Active.right (.k (y := y)) h
    exact ⟨a,.k ⟨_,_,a⟩⟩
  | u u _ =>
    have a := Active.right (.u u) h
    exact ⟨a,.u ⟨_,_,a⟩⟩
  | pair v _ _ ih =>
    obtain ⟨a,b⟩ := ih h
    have w := Active.left (Active.right (.u v) a)
    rw [Nat.add_right_comm,Nat.add_assoc _ _ j,← Nat.add_right_comm _ 1]
    exact ⟨w,.pair ⟨_,_,w⟩ b⟩

def Equal (p t : Raw) (e r : List Raw) (n : Nat) :=
  (¬ Live p ∧ Good t (p ⋄ t) e r n) ∨ (¬ Layer t ∧ Later (p ⋄ t) (t ⋄ t))

theorem weak (a : Equal p t e r n) : After (p ⋄ t) t := by
  rcases a with ⟨d,_⟩ | ⟨_,w⟩
  · exact both (any d) same
  exact trans (weaken w) (both same same)

theorem use (a : Equal p t e r n) (v : Layer t) : ¬ Live p ∧ Good t (p ⋄ t) e r n :=
  a.resolve_right (fun h => h.1 v)

def Basic (n : Nat) :=
  ∀ {p t e r i j}, i < n → Pass p t e r i → Active t r j →
    e.length ≤ r.length+1 ∧ (e.length = r.length+1 → Equal p t e r i)

def Strict (n : Nat) :=
  ∀ {p t e r i j}, i < n → Pass p t e r i → Active t r j →
    Layer p → Layer t → r.length ≤ e.length → Later (p ⋄ t) (t ⋄ t)

def Join (n : Nat) :=
  ∀ {p q t y e s r i j k}, i+j < n → Good q p (y :: e) s i →
    Good t q s r j → Active t r k → Good t (p ⋄ y) e r (i+j)

theorem join {s : List Raw} {k : Nat} (b : Basic n) (ih : Join n) (le : i+j ≤ n)
    (v : Good q p (y :: e) s i) (w : Good t q s r j) (a : Active t r k) :
    Good t (p ⋄ y) e r (i+j) := by
  cases v with
  | step u g =>
    rw [Nat.add_right_comm]
    exact .step (.left u) (ih (by omega) g w a)
  | k => rw [Nat.add_comm]; exact .step .k w
  | u f z =>
    rw [Nat.add_right_comm]
    exact .pair f z w
  | @pair l d _ _ st _ m i f z g =>
    have g' : Good t (l ⋄ y) st r (i+j) := ih (by omega) g w a
    have u := through g' a
    have x := (b (by omega) f u.1).2
    have t := use (x (by simp only [List.length_cons,z])) u.2
    rw [Nat.add_right_comm,Nat.add_assoc m]
    exact .step .u (ih (by omega) t.2 g' a)

theorem self (b : Basic n) (h : i < n) (v : Pass t t e r i) (a : Active t r j) :
    e.length ≤ r.length := by
  obtain ⟨p,q⟩ := b h v a
  by_cases z : e.length = r.length+1
  · have w : Live t := ⟨_,_,a⟩
    rcases q z with ⟨d,_⟩ | ⟨_,u⟩
    · exact (d w).elim
    exact (no_loop u ⟨_,_,.right v a⟩).elim
  omega

theorem strict_self (s : Strict n) (h : i < n) (v : Pass t t e r i)
    (a : Active t r j) (l : Layer t) : e.length < r.length := by
  apply Nat.lt_of_not_ge
  intro w
  exact no_loop (s h v a l l w) ⟨_,_,.right v a⟩

end FrontierResearch.SingleZero
