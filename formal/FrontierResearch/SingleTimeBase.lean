import FrontierResearch.SingleShadowDecision

/-! Whole-body activation clocks for arbitrary ternary rules. -/
namespace FrontierResearch.SingleTimeBase
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y : Row} {a b p q other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}

abbrev On (c : Row) := Active c 0

theorem stuckK (s : Step c (.k ⋄ a) p) : False := by
  cases s with | left t => cases t

theorem stuckU (s : Step c (.u ⋄ a ⋄ b) p) : False := by
  cases s with | left t => exact nu t

theorem take_k (h : Active c 0 (.k ⋄ a ⋄ b) e n) :
    ∃ i, n = i+1 ∧ Active c 0 a e i := by
  rcases parts h with v | ⟨_,_,_,rfl,p,_⟩
  · rcases parts v with w | ⟨_,_,_,rfl,q,t⟩
    · cases w
    cases q with
    | step s => cases s
    | k => exact ⟨_,Nat.add_comm _ _,t⟩
  cases p with | step s => exact (stuckK s).elim

theorem take_u (h : Active c 0 (.u ⋄ a ⋄ b ⋄ t) e n) :
    ∃ i, n = i+1 ∧ Active c 0 (run a b t c) e i := by
  rcases parts h with v | ⟨_,_,_,rfl,p,q⟩
  · rcases parts v with w | ⟨_,_,_,rfl,d,f⟩
    · rcases parts w with z | ⟨_,_,_,rfl,z,y⟩
      · cases z
      cases z with
      | step s => cases s
      | u r => exact ⟨_,Nat.add_right_comm _ _ _,along r y⟩
    cases d with
    | step s => exact (nu s).elim
    | one r => exact ⟨_,Nat.add_right_comm _ _ _,along r f⟩
  cases p with
  | step s => exact (stuckU s).elim
  | two r => exact ⟨_,Nat.add_right_comm _ _ _,along r q⟩

theorem take (v : Step c p q) (h : Active c 0 p e n) : ∃ i, n = i+1 ∧ Active c 0 q e i := by
  induction v generalizing e n with
  | k => exact take_k h
  | u => exact take_u h
  | left a ih =>
    rcases parts h with v | ⟨_,_,_,rfl,p,t⟩
    · obtain ⟨_,rfl,z⟩ := ih v
      exact ⟨_,rfl,.left z⟩
    obtain ⟨_,rfl,g⟩ := needed a p
    exact ⟨_,Nat.add_right_comm _ _ _,.right g t⟩

def Live (c : Row) (p : Raw) := ∃ e n, Active c 0 p e n

def After (c : Row) (p q : Raw) := ∀ {e n}, Active c 0 p e n → ∃ s m, m ≤ n ∧ Active c 0 q s m

def Later (c : Row) (p q : Raw) := ∀ {e n}, Active c 0 p e n → ∃ s m, m < n ∧ Active c 0 q s m

theorem no_loop (h : Later c p p) (v : Live c p) : False := by
  obtain ⟨e,n,t⟩ := v
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    obtain ⟨_,_,b,q⟩ := h t
    exact ih _ b _ q

theorem noK : ¬ Live c .k := by rintro ⟨_,_,v⟩; cases v

theorem noU : ¬ Live c .u := by rintro ⟨_,_,v⟩; cases v

theorem no_ap (a : ¬ Live c p) (b : ¬ Live c t) : ¬ Live c (p ⋄ t) := by
  rintro ⟨_,_,v⟩
  rcases parts v with s | ⟨_,_,_,_,_,t⟩
  · exact a ⟨_,_,s⟩
  exact b ⟨_,_,t⟩

theorem no_move (v : Step c p q) (d : ¬ Live c q) : ¬ Live c p := by
  rintro ⟨_,_,h⟩
  obtain ⟨_,_,t⟩ := take v h
  exact d ⟨_,_,t⟩

theorem refl : After c p p := fun h => ⟨_,_,Nat.le_refl _,h⟩

theorem any (v : ¬ Live c p) : After c p q := fun h => (v ⟨_,_,h⟩).elim

theorem both (a : After c p z) (b : After c q z) : After c (p ⋄ q) z := by
  intro e n v
  rcases parts v with s | ⟨_,_,_,rfl,_,t⟩
  · exact a s
  obtain ⟨_,_,i,w⟩ := b t
  exact ⟨_,_,by omega,w⟩

theorem weaken (a : Later c p q) : After c p q := by
  intro e n v
  obtain ⟨_,_,i,w⟩ := a v
  exact ⟨_,_,Nat.le_of_lt i,w⟩

theorem trans (a : After c p q) (b : After c q t) : After c p t := by
  intro e n v
  obtain ⟨_,_,i,w⟩ := a v
  obtain ⟨_,_,j,u⟩ := b w
  exact ⟨_,_,Nat.le_trans j i,u⟩

theorem before (s : Step c p q) (a : After c q t) : Later c p t := by
  intro e n v
  obtain ⟨_,rfl,w⟩ := take s v
  obtain ⟨_,_,j,u⟩ := a w
  exact ⟨_,_,Nat.lt_succ_of_le j,u⟩

theorem erase (h : headK c p) : After c (p ⋄ t) p := by
  intro e n a
  rcases parts a with u|⟨_,_,_,_,v,_⟩
  · exact ⟨_,_,Nat.le_refl _,u⟩
  exact (excludes h v).elim

end FrontierResearch.SingleTimeBase
