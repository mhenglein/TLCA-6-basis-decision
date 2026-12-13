import FrontierResearch.PairTrace

/-! The composition test forces the right branch with no extra operands.
The choice is an arbitrary term with the two older names f and g. -/
namespace FrontierResearch.PairShield
open T Parallel Head Cancel PairTrace

theorem compare_heads {σ : V m → T n} {i j r v w l b} {a : V n}
    (s : Spine i v r) (p : Path (sub σ v) w) (h : Spine j w l)
    (d : Reaches (σ i) a b) : a = j ∧ b + r = l := by
  obtain ⟨_,q,t⟩ := carry s d
  obtain ⟨_,e,f⟩ := expose ((steps_conv q.steps).symm.trans (steps_conv p.steps)) h
  exact same_spine t e f

theorem no_x {p d : T 3} (hp : Spine (X 2) p 6) {i b} (hd : Reaches d i (b+1))
    (u : T 4) : ¬ Conv (sub (env p d) u) x := by
  intro eq
  obtain ⟨v,j,r,_,s,rest⟩ := trace (expose_name eq) .base
  cases j with
  | none =>
    have c := (compare_heads s rest .base hd).2
    omega
  | some j =>
    cases j with
    | none =>
      have c := ((s.substitute (σ := env p d) hp).bare rest).1
      omega
    | some j =>
      have old : Spine (n := 3) (some j) (env p d (some (some j))) 0 := .base
      cases ((s.substitute (σ := env p d) old).bare rest).2

theorem peel {p d : T 3} (hp : Spine (X 2) p 6) {i b} (hd : Reaches d i (b+1))
    (a : V 2) (diff : i ≠ some a) {u : T 4} {w : T 3}
    (eq : Conv (sub (env p d) u) (var (some a) ⬝ w)) :
    ∃ u' : T 4, Conv (sub (env p d) u') w := by
  obtain ⟨_,q,h⟩ := expose eq (.push .base)
  obtain ⟨v,j,r,t,s,rest⟩ := trace q h
  cases j with
  | none => exact (diff (compare_heads s rest h hd).1).elim
  | some j =>
    cases j with
    | none => cases (same_spine (s.substitute (σ := env p d) hp) rest h).1
    | some j =>
      have old : Spine (n := 3) (some j) (env p d (some (some j))) 0 := .base
      obtain ⟨e,count⟩ := same_spine (s.substitute (σ := env p d) old) rest h
      rw [Nat.zero_add] at count
      cases e
      cases count
      cases s with
      | @push _ arg _ head =>
        cases head
        have path := steps_conv (t.substitute (env p d)).steps
        exact ⟨arg,conv_head_cancel (path.symm.trans eq)⟩

theorem no_gx {p d : T 3} (hp : Spine (X 2) p 6) {i b} (hd : Reaches d i (b+1))
    (diff : i ≠ some (some none)) {u : T 4} (eq : Conv (sub (env p d) u) (g ⬝ x)) :
    False := by
  obtain ⟨a,h⟩ := peel hp hd (some none) diff eq
  exact no_x hp hd a h

theorem force_right {p j : T 3} (hp : Spine (X 2) p 6) {c : T 4}
    (eq : Conv (gate c p j) target) : Conv j target := by
  let d := chain c p 7
  let σ := env p (put j d)
  obtain ⟨_,q,h⟩ := expose eq (.push .base)
  obtain ⟨v,i,r,a,s,rest⟩ := trace (σ := σ) q h
  cases i with
  | none =>
    cases r with
    | zero =>
      cases s
      have doneD : Conv d x := steps_conv (right_path p a 7).steps
      have doneJ : Conv (gate c p j) (fill j x) :=
        (steps_conv (a.substitute σ).steps).trans (fill_conv j doneD)
      rw [fill_refl] at doneJ
      exact doneJ.symm.trans eq
    | succ b =>
      have big := repeat_count p (c := c) (k := b+1) ⟨_,a,s⟩ 7
      have bh : Reaches d (X 2) (b*7+6+1) := by
        rw [show b*7+6+1 = (b+1)*7 by omega]
        exact big
      unfold gate at eq
      rw [expand] at eq
      obtain ⟨u,bad⟩ := peel hp bh none (by intro e; cases e) eq
      exact (no_gx hp bh (by intro e; cases e) bad).elim
  | some i =>
    cases i with
    | none => cases (same_spine (s.substitute (σ := σ) hp) rest h).1
    | some i =>
      have old : Spine (n := 3) (some i) (σ (some (some i))) 0 := .base
      obtain ⟨e,count⟩ := same_spine (s.substitute (σ := σ) old) rest h
      rw [Nat.zero_add] at count
      cases e
      cases count
      cases s with
      | @push _ arg _ head =>
        cases head
        let τ := env p (chain c p 6)
        have dp : Reaches d (some none) (0+1) :=
          ⟨_,a.substitute τ,.push .base⟩
        have bad : Conv (sub (env p (put j d)) arg) (g ⬝ x) :=
          conv_head_cancel ((steps_conv (a.substitute σ).steps).symm.trans eq)
        rw [expand] at bad
        exact (no_gx hp dp (by intro e; cases e) bad).elim

end FrontierResearch.PairShield
