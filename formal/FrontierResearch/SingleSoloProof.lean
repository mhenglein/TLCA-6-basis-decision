import FrontierResearch.SingleSoloWalk

/-! No lone perfect block can supply a closed projection of depth two. -/
namespace FrontierResearch.SingleSoloProof
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open SingleShadowSquare (node square)
open TriadRows (gr kr hole)
variable {H h n i j k m : Nat} {a b p q t x y z : Raw} {e s r : List Raw}
open SingleSoloForm

open SingleSoloLayer SingleSoloJoin SingleSoloWalk

theorem basic (b : Basic H n) (s : Strict H n) (j : Join H n) (le : i ≤ n)
    (v : Pass (rule H) p t e r i) (w : On (rule H) t r m) :
    e.length ≤ r.length+1 ∧ (e.length = r.length+1 → Equal H p t e r i) := by
  cases casesPass v with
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
  | inner f u =>
    obtain ⟨h₁,h₂⟩ := b (by omega) f (.right u w)
    obtain ⟨a₁,a₂⟩ := b (by omega) u w
    simp only [List.length_cons] at h₁ h₂
    refine ⟨by omega,fun _ => ?_⟩
    have h := h₂ (by omega)
    rcases a₂ (by omega) with ⟨d,g⟩ | ⟨f,t⟩
    · obtain ⟨d',g'⟩ := use h (through g w).2
      exact .inl ⟨no_ap (no_ap noU d) d',.step fire (j (by omega) g' g w)⟩
    exact .inr ⟨f,before fire (both (SingleTimeBase.trans (weak h) (weaken t)) (lower _ _))⟩
  | endBlock f u =>
    have a := b (by omega) f (resume u w)
    have q := a.1
    have c := weakWalk b (by omega) u w
    refine ⟨by omega,fun _ => .inr ⟨fun l => ?_,before fire
      (SingleTimeBase.trans (weak (a.2 (by omega))) (lower _ _))⟩⟩
    have z := strictWalk b s (by omega) u w l
    omega

theorem strict (b : Basic H n) (s : Strict H n) (le : i ≤ n)
    (v : Pass (rule H) p t e r i) (w : On (rule H) t r m)
    (lp : Layer H p) (lt : Layer H t) (a : r.length ≤ e.length) :
    Later (rule H) (p ⋄ t) (t ⋄ t) := by
  cases casesPass v with
  | step u g => exact before (.left u) (weaken (s (by omega) g w (next u lp) lt a))
  | k => exact (notK lp).elim
  | u => exact (notU lp).elim
  | one => simp only [List.length_cons] at a; exfalso; omega
  | inner f u =>
    obtain ⟨h₁,h₂⟩ := b (by omega) f (.right u w)
    obtain ⟨a₁,a₂⟩ := b (by omega) u w
    simp only [List.length_cons] at h₁ h₂
    have l := part lp
    have z : ¬ _ := fun e => (use (a₂ e) lt).1 (live l)
    have h : Later (rule H) _ _ := s (by omega) u w l lt (by omega)
    intro e' n' t'
    exact before fire (both (SingleTimeBase.trans (weak (h₂ (by omega))) (weaken h)) (lower _ _)) t'
  | endBlock f u =>
    have h := b (by omega) f (resume u w)
    have z := strictWalk b s (by omega) u w lt
    intro e' n' t'
    exact before fire
      (SingleTimeBase.trans (weak (h.2 (by have := h.1;omega))) (lower _ _)) t'

theorem together (n : Nat) : Basic H n ∧ Strict H n ∧ Join H n := by
  induction n with
  | zero =>
    unfold Basic Strict Join
    refine ⟨?_,?_,?_⟩ <;> intros <;> exfalso <;> omega
  | succ n ih =>
    obtain ⟨b,s,j⟩ := ih
    exact ⟨fun h => basic b s j (Nat.le_of_lt_succ h),
      fun h => strict b s (Nat.le_of_lt_succ h),
      fun h => SingleSoloJoin.join b j (Nat.le_of_lt_succ h)⟩

theorem bound (v : Pass (rule H) p t e r i) (w : On (rule H) t r m) : e.length ≤ r.length+1 :=
  ((together (H:=H) (i+1)).1 (Nat.lt_succ_self _) v w).1


theorem excluded (H : Nat) : ¬ Complete (LastBlock.basis (rule H)) := by
  intro h
  obtain ⟨_,_,_,v⟩ := obstruction h
  exact Nat.not_succ_le_self _ (bound v (.hit rfl))

theorem every (h : Nat) :
    ¬ Complete (LastBlock.basis (SingleRear.rule (square h))) := by
  cases h with
  | zero => exact SingleShadowDecision.empty
  | succ h => exact excluded h

end FrontierResearch.SingleSoloProof
