import FrontierResearch.SingleZero

/-! On a successful activation a transmitted block loses at most one
argument. The equality and strict estimates depend on each other. -/
namespace FrontierResearch.SingleLoss
open SingleTrace SinglePass SingleClock SingleZero

theorem basic (b : Basic n) (s : Strict n) (j : Join n) (le : i ≤ n)
    (v : Pass p t e r i) (w : Active t r m) :
    e.length ≤ r.length+1 ∧ (e.length = r.length+1 → Equal p t e r i) := by
  cases v with
  | step u g =>
    have z := b (by omega) g w
    refine ⟨z.1,fun h => ?_⟩
    rcases z.2 h with ⟨d,x⟩ | ⟨f,y⟩
    · exact .inl ⟨no_move u d,.step (.left u) x⟩
    exact .inr ⟨f,before (.left u) (weaken y)⟩
  | k => exact ⟨Nat.le_refl _,fun _ => .inl ⟨noK,.k⟩⟩
  | u g =>
    have q := (b (by omega) g (.left w)).1
    simp only [List.length_cons] at *
    exact ⟨by omega,fun _ => .inl ⟨noU,.u g (by omega)⟩⟩
  | one => simp only [List.length_cons]; exact ⟨by omega,by intro; exfalso; omega⟩
  | inner v u =>
    obtain ⟨h₁,h₂⟩ := b (by omega) v (.right u w)
    obtain ⟨a₁,a₂⟩ := b (by omega) u w
    simp only [List.length_cons] at h₁ h₂
    refine ⟨by omega,fun _ => ?_⟩
    have h := h₂ (by omega)
    rcases a₂ (by omega) with ⟨d,g⟩ | ⟨f,t⟩
    · obtain ⟨d',g'⟩ := use h (through g w).2
      exact .inl ⟨no_ap (no_ap noU d) d',.step .u (j (by omega) g' g w)⟩
    exact .inr ⟨f,before .u (both (trans (weak h) (weaken t)) same)⟩
  | first g =>
    have q := (b (by omega) g (.left w)).1
    simp only [List.length_cons]
    exact ⟨by omega,by intro; exfalso; omega⟩
  | second v u =>
    have a := b (by omega) v (.right u w)
    have q := a.1
    have t := self b (by omega) u w
    refine ⟨by omega,fun _ => .inr ⟨fun l => ?_,before .u (weak (a.2 (by omega)))⟩⟩
    have z := strict_self s (by omega) u w l
    omega

theorem strict (b : Basic n) (s : Strict n) (le : i ≤ n)
    (v : Pass p t e r i) (w : Active t r m)
    (lp : Layer p) (lt : Layer t) (a : r.length ≤ e.length) :
    Later (p ⋄ t) (t ⋄ t) := by
  cases v with
  | step u g => exact before (.left u) (weaken (s (by omega) g w (next u lp) lt a))
  | k => exact (notK lp).elim
  | u => exact (notU lp).elim
  | one => simp only [List.length_cons] at a; exfalso; omega
  | inner v u =>
    obtain ⟨h₁,h₂⟩ := b (by omega) v (.right u w)
    obtain ⟨a₁,a₂⟩ := b (by omega) u w
    simp only [List.length_cons] at h₁ h₂
    have l := part lp
    have z : ¬ _ := fun e => (use (a₂ e) lt).1 (live l)
    have h : Later _ _ := s (by omega) u w l lt (by omega)
    intro e' n' t'
    exact before .u (both (trans (weak (h₂ (by omega))) (weaken h)) same) t'
  | first g =>
    have q := b (by omega) g (.left w)
    simp only [List.length_cons] at a
    intro e' n' t'
    exact before .u (weak (q.2 (by have := q.1; omega))) t'
  | second v u =>
    have h := b (by omega) v (.right u w)
    have z := strict_self s (by omega) u w lt
    intro e' n' t'
    exact before .u (weak (h.2 (by have := h.1; omega))) t'

theorem together (n : Nat) : Basic n ∧ Strict n ∧ Join n := by
  induction n with
  | zero =>
    unfold Basic Strict Join
    refine ⟨?_,?_,?_⟩ <;> intros <;> exfalso <;> omega
  | succ n ih =>
    obtain ⟨b,s,j⟩ := ih
    exact ⟨fun h => basic b s j (Nat.le_of_lt_succ h),
      fun h => strict b s (Nat.le_of_lt_succ h),
      fun h => SingleZero.join b j (Nat.le_of_lt_succ h)⟩

theorem bound (v : Pass p t e r i) (w : Active t r m) : e.length ≤ r.length+1 :=
  ((together (i+1)).1 (Nat.lt_succ_self _) v w).1

end FrontierResearch.SingleLoss
