import FrontierResearch.SinglePass

/-! Compare delays without computing a least trace, or deciding whether
an activation exists. Stacks and their lengths may change in a comparison. -/
namespace FrontierResearch.SingleClock
open SingleTrace SinglePass

def Live (p : Raw) := ∃ e n, Active p e n

def After (p q : Raw) := ∀ {e n}, Active p e n → ∃ s m, m ≤ n ∧ Active q s m

def Later (p q : Raw) := ∀ {e n}, Active p e n → ∃ s m, m < n ∧ Active q s m

theorem no_loop (h : Later p p) (v : Live p) : False := by
  obtain ⟨e,n,t⟩ := v
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    obtain ⟨_,_,b,q⟩ := h t
    exact ih _ b _ q

theorem noK : ¬ Live .k := by rintro ⟨_,_,v⟩; cases v

theorem noU : ¬ Live .u := by rintro ⟨_,_,v⟩; cases v

theorem no_ap (a : ¬ Live p) (b : ¬ Live t) : ¬ Live (p ⋄ t) := by
  rintro ⟨_,_,v⟩
  rcases SinglePass.split v with s | ⟨_,_,_,_,_,t⟩
  · exact a ⟨_,_,s⟩
  exact b ⟨_,_,t⟩

theorem no_move (v : Move p q) (d : ¬ Live q) : ¬ Live p := by
  rintro ⟨_,_,h⟩
  obtain ⟨_,_,t⟩ := take v h
  exact d ⟨_,_,t⟩

theorem same : After p p := fun h => ⟨_,_,Nat.le_refl _,h⟩

theorem any (v : ¬ Live p) : After p q := fun h => (v ⟨_,_,h⟩).elim

theorem both (a : After p z) (b : After q z) : After (p ⋄ q) z := by
  intro e n v
  rcases SinglePass.split v with s | ⟨_,_,_,rfl,_,t⟩
  · exact a s
  obtain ⟨_,_,i,w⟩ := b t
  exact ⟨_,_,by omega,w⟩

theorem weaken (a : Later p q) : After p q := by
  intro e n v
  obtain ⟨_,_,i,w⟩ := a v
  exact ⟨_,_,Nat.le_of_lt i,w⟩

theorem trans (a : After p q) (b : After q t) : After p t := by
  intro e n v
  obtain ⟨_,_,i,w⟩ := a v
  obtain ⟨_,_,j,u⟩ := b w
  exact ⟨_,_,Nat.le_trans j i,u⟩

theorem before (s : Move p q) (a : After q t) : Later p t := by
  intro e n v
  obtain ⟨_,rfl,w⟩ := take s v
  obtain ⟨_,_,j,u⟩ := a w
  exact ⟨_,_,Nat.lt_succ_of_le j,u⟩

inductive Layer : Raw → Prop
  | step {p q} : Move p q → Layer q → Layer p
  | k {t} : Live (.k ⋄ t) → Layer (.k ⋄ t)
  | u {t} : Live (.u ⋄ t) → Layer (.u ⋄ t)
  | pair {a b} : Live (.u ⋄ a ⋄ b) → Layer a → Layer (.u ⋄ a ⋄ b)

theorem live (p : Layer t) : Live t := by
  induction p with
  | step s v ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,push s h⟩
  | k h | u h | pair h => exact h

theorem next (d : Move p q) (v : Layer p) : Layer q := by
  cases v with
  | step s w => cases SingleSuffix.unique d s; exact w
  | k => exact (nk d).elim
  | u => exact (nu d).elim
  | pair => exact (nu2 d).elim

theorem part (v : Layer (.u ⋄ a ⋄ b)) : Layer a := by
  cases v with
  | step s => exact (nu2 s).elim
  | pair _ h => exact h

theorem notK (v : Layer .k) : False := by cases v with | step s => cases s

theorem notU (v : Layer .u) : False := by cases v with | step s => cases s

end FrontierResearch.SingleClock
