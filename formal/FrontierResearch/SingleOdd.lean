import FrontierResearch.SingleCriterion

/-! For U t b x = b {t}^m (t x) t, odd m permits a depth-two
projection. A pair of operands restores U z. Two further operations
use this fact to remove blocks of three and four operands. -/
namespace FrontierResearch.SingleOdd
open T SingleWire SingleSeries
open LastBlock (basis)

def U (m : Nat) : T n := u (rule m 1)
def H (m : Nat) : T n := pad (m+1) (U m)
def A (m : Nat) : T n := pad (m+1) k

/-- The first operand of each pair is H. The very last operand is arbitrary. -/
theorem pairs (m i : Nat) (z w : T n) :
    Conv (list (U m ⬝ z) (H m) (2*i+1) ⬝ w) (U m ⬝ z) := by
  induction i generalizing w with
  | zero => exact extract m 1 z (U m) w
  | succ i ih =>
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega]
    exact (Conv.ap (.ap (ih (H m)) (.refl _)) (.refl _)).trans (extract m 1 z (U m) w)

/-- In the list of m copies of H followed by H a, H, w, the exceptional
H a is in the second position of a pair. -/
theorem restore (h : m % 2 = 1) {p z : T n} (v : Conv p (U m ⬝ z)) (a w : T n) :
    Conv (U m ⬝ H m ⬝ p ⬝ a ⬝ w) (U m ⬝ z) := by
  have r := pairs m (m/2) z (H m ⬝ a)
  rw [show 2*(m/2)+1 = m by omega] at r
  have b := Conv.ap (Conv.ap (.refl (U m ⬝ H m)) v) (.refl a)
  exact (Conv.ap (b.trans (act m 1 (H m) (U m ⬝ z) a)) (.refl w)).trans
    ((Conv.ap (.ap r (.refl _)) (.refl _)).trans (extract m 1 z (U m) w))

def Q (m : Nat) : T n := call m 1 (U m) (U m ⬝ H m)
def L (m : Nat) (g : T n) := call m 1 g (Q m)
def M (m : Nat) (g : T n) := call m 1 (L m g) (U m ⬝ H m)

theorem oldQ (m : Nat) : Old (rule m 1) (Q m : T (n+1)) :=
  old_call (old_u _) (old_ap (old_u _) (old_pad _ (old_u _)))

theorem oldL {g : T (n+1)} (v : Old (rule m 1) g) : Old (rule m 1) (L m g) :=
  old_call v (oldQ m)

theorem oldM {g : T (n+1)} (v : Old (rule m 1) g) : Old (rule m 1) (M m g) :=
  old_call (oldL v) (old_ap (old_u _) (old_pad _ (old_u _)))

theorem actQ (h : m % 2 = 1) (z w : T n) : Conv (Q m ⬝ z ⬝ w) (U m ⬝ z) :=
  (Conv.ap (run m 1 (U m) (U m ⬝ H m) z) (.refl w)).trans (restore h (.refl _) (U m) w)

theorem liftU (h : m % 2 = 1) (g z : T n) : Conv (L m g ⬝ z) (U m ⬝ (g ⬝ z)) :=
  (run m 1 g (Q m) z).trans (actQ h _ _)

theorem three (h : m % 2 = 1) (g z c d : T n) :
    Conv (L m g ⬝ z ⬝ A m ⬝ c ⬝ d) (g ⬝ z) := by
  have v := Conv.ap (Conv.ap (liftU h g z) (.refl (A m))) (.refl c)
  exact (Conv.ap (v.trans (extract m 1 (g ⬝ z) k c)) (.refl d)).trans (k_two _ _)

theorem four (h : m % 2 = 1) (g z a c d : T n) :
    Conv (M m g ⬝ z ⬝ a ⬝ A m ⬝ c ⬝ d) (g ⬝ z) := by
  have r := (Conv.ap (run m 1 (L m g) (U m ⬝ H m) z) (.refl a)).trans
    (restore h (liftU h g z) (L m g) a)
  have v := Conv.ap (Conv.ap r (.refl (A m))) (.refl c)
  exact (Conv.ap (v.trans (extract m 1 (g ⬝ z) k c)) (.refl d)).trans (k_two _ _)

theorem split_list (p a : T n) (j i : Nat) :
    list p a (j+i) = list (list p a j) a i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_succ,list_succ,list_succ _ _ i,ih]

/-- For odd i at least three, i+1 is four or six plus a multiple of four.
The last operand in every block may be arbitrary. -/
theorem blocks (h : m % 2 = 1) (n i : Nat) (lo : 3 ≤ i) (odd : i % 2 = 1) :
    ∃ p : T (n+1), Old (rule m 1) p ∧ ∀ z w,
      Conv (list (p ⬝ z) (A m) i ⬝ w) (U m ⬝ z) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : i = 3
    · subst i
      exact ⟨_,oldM (m := m) (old_u _),fun z w => four h (U m) z (A m) (A m) w⟩
    by_cases b : i = 5
    · subst i
      refine ⟨_,oldL (oldL (m := m) (old_u _)),fun z w => ?_⟩
      have e := three h (L m (U m)) z (A m) (A m)
      exact (Conv.ap (.ap (.ap e (.refl _)) (.refl _)) (.refl _)).trans
        (three h (U m) z (A m) w)
    obtain ⟨p,t,v⟩ := ih (i-4) (by omega) (by omega) (by omega)
    refine ⟨_,oldM t,fun z w => ?_⟩
    have e := four h p z (A m) (A m) (A m)
    rw [show i = 4+(i-4) by omega,split_list]
    exact (Conv.ap (SingleMany.carry e (A m) (i-4)) (.refl w)).trans (v z w)

/-- Supply the next operand before using the equation. -/
theorem projection (m n : Nat) (h : m % 2 = 1) :
    ∃ d : T (n+1), Old (rule m 1) d ∧ ∀ z w, Conv (d ⬝ z ⬝ w) (k ⬝ z) := by
  by_cases one : m = 1
  · subst m
    let t := L 1 (k : T (n+1))
    refine ⟨_,old_call (old_k _) (oldL (m := 1) (old_k _)),fun z w => ?_⟩
    let y := k ⬝ (k ⬝ z)
    have e := (run 1 1 k t z).trans (.ap (liftU h k (k ⬝ z)) (.refl k))
    exact (Conv.ap e (.refl w)).trans ((act 1 1 y k w).trans
      ((Conv.ap (k_two y (y ⬝ w)) (.refl y)).trans (k_two _ _)))
  obtain ⟨p,t,v⟩ := blocks h n m (by omega) h
  refine ⟨_,old_call t (old_ap (old_u _) (old_pad (m+1) (old_k _))),fun z w => ?_⟩
  have e := (run m 1 p (U m ⬝ A m) z).trans (act m 1 (A m) (p ⬝ z) p)
  exact (Conv.ap (e.trans (.ap (v z (A m ⬝ p)) (.refl _))) (.refl w)).trans
    (extract m 1 z k w)

/-- The extra padded call turns the two-input action into a wrapper
without cancelling an application to a fresh variable. -/
theorem complete (m : Nat) (h : m % 2 = 1) :
    Complete (basis (SingleMany.rule m 1 0)) := by
  apply enough _ (copy m 0)
  intro n
  obtain ⟨d,t,v⟩ := projection m n h
  apply SingleProject.two
  exact ⟨_,old_call (old_k _) t,fun z => (run m 1 k d z).trans (v (k ⬝ z) k)⟩

end FrontierResearch.SingleOdd
