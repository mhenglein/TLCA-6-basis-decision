import FrontierResearch.SingleSolitary

/-! When the middle is a y a, replace its two operands at once in the exceptional head computation. The two replacements can carry different stacks. -/
namespace FrontierResearch.SingleShortPair
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleValid SinglePairing SingleWord
open SingleHead (Hit hit_step hit_closed transport)
open SingleStation (Network action)
open SingleYield (ap lift)

theorem pairD (s : Network) (i : Valid s.c t) (j : Valid s.c (a ⋄ y ⋄ a))
    (v : Valid s.c a) (n : ¬ Path s.c a F) : ¬¬ Valid s.c (t ⋄ (a ⋄ y ⋄ a) ⋄ a) := by
  intro no
  apply no
  apply SingleValid.apply _ v n
  apply Valid.ap i j
  intro e
  constructor
  · intro u
    exact no (.big ⟨X,_,_,ap (ap u _) _,rfl⟩)
  · intro u
    apply no
    let b := a ⋄ y ⋄ a
    refine .late ⟨1,back (lift u [b,a,X]) ?_⟩
    apply (hit_step (action s _ _ _)).mpr
    obtain ⟨l,g,h,_,_⟩ := SingleStation.first s b X
    obtain ⟨x,r,t',q⟩ := SingleStation.second s b X
    have eq := (List.cons.inj (h.symm.trans q)).2
    rw [eq] at h
    rw [h,stack,stack]
    have f : Hit s.c b := ⟨_,e,rfl⟩
    exact stack_hit (transport (hit_closed _) (show Hit s.c (a ⋄ y ⋄ a) from f)
      (.ap (.ap .same (.win (stack_hit f l))) (.win (stack_hit f r)))) _

inductive End : Word → Prop
  | left : End (.L w)
  | first : End (.D .start)
  | later : End (.D (.L w))

theorem formEnd (b : End w) (a z : Raw) :
    ∃ y, form a z w = a ⋄ y ∨ form a z w = a ⋄ y ⋄ a := by
  cases b with
  | left => exact ⟨_,.inl rfl⟩
  | first | later => exact ⟨_,.inr rfl⟩

theorem ok (m r : Nat) (h : End w)
    (e : ∀ {a z}, Valid (rule (copies m) w (copies r)) a →
      (¬ Path (rule (copies m) w (copies r)) a F) →
      Valid (rule (copies m) w (copies r)) z →
      ¬¬ Valid (rule (copies m) w (copies r)) (form a z w)) :
    Preserves (net (copies m) w (copies r)) := by
  intro a b z v n i j no
  let s := net (copies m) w (copies r)
  have g := SingleSuffix.unique (Step.u (c := s.c) (a := a) (b := b) (z := z)) (s.move a b z)
  apply e v n j
  intro t
  rw [g] at no
  change ¬ Valid s.c (stack (stack b (SingleWord.fill a (copies m)) ⋄ form a z w ⋄ a)
    (SingleWord.fill a (copies r))) at no
  obtain ⟨y,f | f⟩ := formEnd h a z
  · rw [f] at t no
    exact pair s (add i v n m) t v n (fun d => no (add d v n r))
  · rw [f] at t no
    exact pairD s (add i v n m) t v n (fun d => no (add d v n r))

end FrontierResearch.SingleShortPair
