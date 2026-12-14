import FrontierResearch.SingleCriterion

/-! Follow the origin of a final free head for V a b z = b (a z) (z z).
Stacks list the next operand first. The counts are whole K,V head steps.
Unselected copies stay in the stack and may themselves be used. -/
namespace FrontierResearch.SinglePass
open SingleTrace
open SingleThree (remaining)

abbrev Move := Step remaining

/-- A path from p t with stack e to a selected copy of t with stack r.
The final step exposing t is included. Nothing inside that copy has yet
been inspected. -/
inductive Pass : Raw → Raw → List Raw → List Raw → Nat → Prop
  | step {p q t e r n} : Move p q → Pass q t e r n → Pass p t e r (n+1)
  | k {t y e} : Pass .k t (y :: e) e 1
  | u {t y z e r n} : Pass y (t ⋄ z) ((z ⋄ z) :: e) r n →
      Pass .u t (y :: z :: e) (z :: r) (n+1)
  | one {a t z e} : Pass (.u ⋄ a) t (z :: e) ((a ⋄ z) :: (z ⋄ z) :: e) 1
  | inner {a b t e s r n m} :
      Pass b (a ⋄ t) ((t ⋄ t) :: e) s n → Pass a t s r m →
      Pass (.u ⋄ a ⋄ b) t e r (n+m+1)
  | first {a b t e s n} :
      Pass (b ⋄ (a ⋄ t)) (t ⋄ t) e s n →
      Pass (.u ⋄ a ⋄ b) t e (t :: s) (n+1)
  | second {a b t e s r n m} :
      Pass (b ⋄ (a ⋄ t)) (t ⋄ t) e s n → Pass t t s r m →
      Pass (.u ⋄ a ⋄ b) t e r (n+m+1)

/-- The occurrence of X that supplies the final free head is inside
the first term, even when the stack contains more occurrences. -/
inductive Active : Raw → List Raw → Nat → Prop
  | hit {e} : Active X e 0
  | left {p t e n} : Active p (t :: e) n → Active (p ⋄ t) e n
  | right {p t e r n m} : Pass p t e r n → Active t r m → Active (p ⋄ t) e (n+m)

theorem split (h : Active (p ⋄ t) e n) :
    Active p (t :: e) n ∨ ∃ r i j, n = i+j ∧ Pass p t e r i ∧ Active t r j := by
  cases h with
  | left v => exact .inl v
  | right a b => exact .inr ⟨_,_,_,rfl,a,b⟩

theorem nk (h : Move (.k ⋄ a) q) : False := by
  cases h with | left v => cases v

theorem nu (h : Move (.u ⋄ a) q) : False := by
  cases h with | left v => cases v

theorem nu2 (h : Move (.u ⋄ a ⋄ b) q) : False := by
  cases h with | left v => exact nu v

theorem needed (h : Move p q) (g : Pass p t e r n) :
    ∃ i, n = i+1 ∧ Pass q t e r i := by
  cases g with
  | step a b => cases SingleSuffix.unique h a; exact ⟨_,rfl,b⟩
  | k | u => cases h
  | one => exact (nu h).elim
  | inner | first | second => exact (nu2 h).elim

theorem push (v : Move p q) (h : Active q e n) : Active p e (n+1) := by
  induction v generalizing e n with
  | k =>
    rw [Nat.add_comm]
    exact .left (.right .k h)
  | u =>
    change Active (_ ⋄ (_ ⋄ _) ⋄ (_ ⋄ _)) _ _ at h
    rcases split h with u | ⟨_,_,_,rfl,q,w⟩
    · rcases split u with z | ⟨_,_,_,rfl,p,t⟩
      · rw [Nat.add_comm]
        exact .left (.right .one z)
      rcases split t with v | ⟨_,_,_,rfl,a,b⟩
      · rw [Nat.add_right_comm]
        exact .left (.left (.right (.u p) v))
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact .right (.inner p a) b
    rcases split w with v | ⟨_,_,_,rfl,a,b⟩
    · rw [Nat.add_right_comm]
      exact .right (.first q) v
    rw [← Nat.add_assoc,Nat.add_right_comm]
    exact .right (.second q a) b
  | left a ih =>
    rcases split h with v | ⟨_,_,_,rfl,p,t⟩
    · exact .left (ih v)
    rw [Nat.add_right_comm]
    exact .right (.step a p) t

theorem take_k (h : Active (.k ⋄ a ⋄ b) e n) :
    ∃ i, n = i+1 ∧ Active a e i := by
  rcases split h with v | ⟨_,_,_,rfl,p,_⟩
  · rcases split v with w | ⟨_,_,_,rfl,q,t⟩
    · cases w
    cases q with
    | step s => cases s
    | k => exact ⟨_,Nat.add_comm _ _,t⟩
  cases p with | step s => exact (nk s).elim

theorem take_u (h : Active (.u ⋄ a ⋄ b ⋄ t) e n) :
    ∃ i, n = i+1 ∧ Active (b ⋄ (a ⋄ t) ⋄ (t ⋄ t)) e i := by
  rcases split h with v | ⟨_,_,_,rfl,p,q⟩
  · rcases split v with w | ⟨_,_,_,rfl,d,f⟩
    · rcases split w with z | ⟨_,_,_,rfl,c,y⟩
      · cases z
      cases c with
      | step s => cases s
      | u r => exact ⟨_,Nat.add_right_comm _ _ _,.left (.right r (.left y))⟩
    cases d with
    | step s => exact (nu s).elim
    | one => exact ⟨_,Nat.add_comm _ _,.left (.left f)⟩
  cases p with
  | step s => exact (nu2 s).elim
  | inner d f =>
    refine ⟨_,?_,.left (.right d (.right f q))⟩
    omega
  | first d => exact ⟨_,Nat.add_right_comm _ _ _,.right d (.left q)⟩
  | second d f =>
    refine ⟨_,?_,.right d (.right f q)⟩
    omega

theorem take (v : Move p q) (h : Active p e n) : ∃ i, n = i+1 ∧ Active q e i := by
  induction v generalizing e n with
  | k => exact take_k h
  | u => exact take_u h
  | left a ih =>
    rcases split h with v | ⟨_,_,_,rfl,p,t⟩
    · obtain ⟨_,rfl,z⟩ := ih v
      exact ⟨_,rfl,.left z⟩
    obtain ⟨_,rfl,g⟩ := needed a p
    exact ⟨_,Nat.add_right_comm _ _ _,.right g t⟩

theorem origin (h : Path remaining p X) : ∃ n, Active p [] n := by
  generalize q : X = z at h
  induction h with
  | done => cases q; exact ⟨_,.hit⟩
  | more s _ ih =>
    obtain ⟨_,b⟩ := ih q
    exact ⟨_,push s b⟩

theorem from_inside (h : Active p e n) (v : old p) : False := by
  induction h with
  | hit => exact v rfl
  | left _ ih => exact ih v.1
  | right _ _ ih => exact ih v.2

end FrontierResearch.SinglePass
