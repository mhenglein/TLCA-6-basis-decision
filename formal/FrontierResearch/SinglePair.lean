import FrontierResearch.SingleUnwind

/-! No leading t arguments. Strip two copies of U at a time for odd
iteration counts. For even counts the coprime theorem already applies. -/
namespace FrontierResearch.SinglePair
open T SingleWire SingleSeries
open LastBlock (basis)

def v (j : Nat) : T n := u (rule 0 j)

theorem one (r j : Nat) (a x y : T n) :
    Conv (iter (v r ⬝ a) (pad (j+1) x) (j+1) ⬝ y) (x ⬝ a) := by
  obtain ⟨z,h,e⟩ := SingleLength.stack 0 r j a (pad (j+1) x) y
  rw [Nat.mul_one] at h
  exact e.trans (.ap (SingleLength.zero (SingleLength.cancel _ 0 h)) (.refl _))

def L (j : Nat) (a : T n) := v j ⬝ k ⬝ (v j ⬝ (v j ⬝ a) ⬝ k)
def B (j : Nat) (a b : T n) := v j ⬝ k ⬝ (v j ⬝ (v j ⬝ a) ⬝ (v j ⬝ b))

theorem flip (j : Nat) (a x : T n) : Conv (L (j+1) a ⬝ x) (x ⬝ a) := by
  have t := SingleLength.block_act 0 (j+1) a (pad (j+1) x)
  exact (run 0 (j+1) _ _ x).trans ((Conv.ap t (.refl k)).trans (one (j+1) j a x k))

theorem triple (j : Nat) (a b x : T n) :
    Conv (B (j+1) a b ⬝ x) (x ⬝ a ⬝ b ⬝ k) := by
  let w := v (j+1) ⬝ a
  let y := pad (j+1) x
  have p := act 0 (j+1) w (v (j+1) ⬝ b) y
  have q := act 0 (j+1) b (iter w y (j+1)) w
  have d := q.trans (.ap (one (j+1) j a x _) (.refl _))
  exact (act 0 (j+1) k _ x).trans (.ap (p.trans d) (.refl _))

theorem keepL {a : T (n+1)} (h : Old (rule 0 j) a) : Old (rule 0 j) (L j a) :=
  old_ap (old_ap (old_u _) (old_k _))
    (old_ap (old_ap (old_u _) (old_ap (old_u _) h)) (old_k _))

theorem keepB {a b : T (n+1)} (h : Old (rule 0 j) a) (g : Old (rule 0 j) b) :
    Old (rule 0 j) (B j a b) :=
  old_ap (old_ap (old_u _) (old_k _))
    (old_ap (old_ap (old_u _) (old_ap (old_u _) h)) (old_ap (old_u _) g))

def D (j : Nat) : Nat → T n
  | 0 => B j k (pad (j-1) k)
  | i+1 => B j (k ⬝ L j (k ⬝ D j i)) k

theorem keepD (j i : Nat) : Old (rule 0 j) (D j i : T (n+1)) := by
  induction i with
  | zero => exact keepB (old_k _) (old_pad _ (old_k _))
  | succ _ ih => exact keepB (old_ap (old_k _) (keepL (old_ap (old_k _) ih))) (old_k _)

theorem base (j : Nat) (x : T n) :
    Conv (D (j+2) 0 ⬝ (v (j+2) ⬝ (v (j+2) ⬝ x))) x := by
  let w := v (j+2) ⬝ x
  let y := pad (j+1) k (n := n)
  have a := (act 0 (j+2) w k y).trans (k_two _ _)
  have b := (act 0 (j+2) x (iter w y (j+1)) k).trans
    ((Conv.ap (one (j+2) j x k (iter x k (j+2))) (.refl x)).trans (k_two _ _))
  exact (triple (j+1) k y (v (j+2) ⬝ w)).trans ((Conv.ap a (.refl _)).trans b)

theorem remove_two (j i : Nat) (x : T n) :
    Conv (D (j+1) (i+1) ⬝ (v (j+1) ⬝ (v (j+1) ⬝ x))) (D (j+1) i ⬝ x) := by
  let w := v (j+1) ⬝ x
  let p := D (j+1) i (n := n)
  have a := extract 0 (j+1) w (L (j+1) (k ⬝ p)) k
  have b := (flip j (k ⬝ p) w)
  exact (triple j _ k (v (j+1) ⬝ w)).trans
    ((Conv.ap (a.trans b) (.refl k)).trans (extract 0 (j+1) x p k))

theorem compute (j i : Nat) (x : T n) :
    Conv (D (j+2) i ⬝ iter (v (j+2)) x (2*i+2)) x := by
  induction i with
  | zero => exact base j x
  | succ i ih =>
    rw [show 2*(i+1)+2 = 2*i+2+2 by omega]
    exact (remove_two (j+1) i (iter (v (j+2)) x (2*i+2))).trans ih

theorem odd (i : Nat) : Complete (basis (rule 0 (2*i+3))) := by
  apply SinglePeriod.from_identity
  intro n
  let j := 2*i+3
  let p := D j i (n := n+1)
  have a : Old (rule 0 j) p := keepD _ _
  have b := keepL (old_ap (old_k _) a)
  refine ⟨_,old_call (old_u _) b,fun x => ?_⟩
  let y := iter (v j) x (2*i+2)
  have c := extract 0 j y p (v j)
  exact (run 0 j (v j) _ x).trans
    ((Conv.ap (flip (2*i+2) (k ⬝ p) (v j ⬝ y)) (.refl _)).trans
      (c.trans (compute (2*i+1) i x)))

theorem none (j : Nat) : Complete (basis (rule 0 (j+2))) := by
  rcases Nat.mod_two_eq_zero_or_one (j+1) with a | b
  · rw [show j+2 = 2*(j/2)+3 by omega]
    exact odd _
  · apply SingleCompose.complete
    change Nat.gcd (j+1) 2 = 1
    rw [Nat.gcd_comm,Nat.gcd_rec,b,Nat.gcd_one_left]

/-- No coprimality condition. The first binder is used m+j+3 times.
The other two are used exactly once each. -/
theorem complete (m j : Nat) : Complete (basis (rule m (j+2))) := by
  cases m with
  | zero => exact none j
  | succ m => exact SingleUnwind.complete m j

end FrontierResearch.SinglePair
