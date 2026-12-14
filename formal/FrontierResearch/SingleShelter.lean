import FrontierResearch.SingleResolve

/-! If the first two slots are independent of the third input, a computation using only copies of U and the marked input can ignore all later operands. Use success as a premise, without assuming termination. -/
namespace FrontierResearch.SingleShelter
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleSeen (Seen)
open SingleReturn
open SingleResolve (Frame)

inductive Inside (a z : Raw) : Raw → Raw → Prop
  | input : Inside a z X z
  | same : Inside a z a a
  | ap : Inside a z p q → Inside a z r t → Inside a z (p ⋄ r) (q ⋄ t)

def Two (s : Frame) := ∀ {a z p q}, Inside a z p q →
  ∃ b d l b' d' l', s.before p = b :: d :: l ∧ s.before q = b' :: d' :: l' ∧
    Inside a z b b' ∧ Inside a z d d'

theorem drop (h : Path c p q) (v : Seen c p n) : ∃ i, i ≤ n ∧ Seen c q i := by
  induction h generalizing n with
  | done => exact ⟨_,Nat.le_refl _,v⟩
  | more m _ ih =>
    obtain ⟨n,rfl,j⟩ := SingleSeen.remove m v
    obtain ⟨i,g,u⟩ := ih j
    exact ⟨i,Nat.le_trans g (Nat.le_succ _),u⟩

theorem travel (s : Frame) (h : Two s) (q : Path s.c a .u)
    (g : Inside a z p p') (u : Inside a z b b') (k : Inside a z d d')
    (v : Seen s.c (stack (p ⋄ b ⋄ d) l) n) : To s.c (p' ⋄ b' ⋄ d') z := by
  induction n using Nat.strongRecOn generalizing p p' b b' d d' l with
  | ind n ih =>
    induction g generalizing b b' d d' l with
    | input => exact arg (arg (refl _ _) _) _
    | ap _ r f _ => exact arg (f r u (l := _ :: l) v) _
    | same =>
      obtain ⟨i,e,y⟩ := drop (SingleYield.lift (SingleYield.ap (SingleYield.ap q _) _) _) v
      cases l with
      | nil => exact (SingleSeen.blocked .u2 y).elim
      | cons x t =>
        obtain ⟨j,rfl,m⟩ := SingleSeen.remove (stack_step (SingleResolve.action s b d x) t) y
        obtain ⟨b₁,b₂,r,b₁',b₂',r',f,f',g₁,g₂⟩ := h u
        rw [← stack_append,SingleResolve.supply,f,List.cons_append,List.cons_append,List.cons_append,List.cons_append] at m
        have w := ih j (by omega) k g₁ g₂ (l := (r ++ s.middle b x :: s.first b :: s.after b) ++ t) m
        refine before (SingleYield.ap (SingleYield.ap q _) _) ?_
        refine SingleReturn.next (fun y => before (.more (s.move b' d' y) .done) ?_)
        rw [f',stack,stack]
        exact given (arg (arg (given w _) _) _) _

end FrontierResearch.SingleShelter
