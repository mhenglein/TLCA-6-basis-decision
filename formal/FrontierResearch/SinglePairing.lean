import FrontierResearch.SingleValid

/-! The first trailing a protects the pair even if a y reaches the bare payload. Only a hit at the head is used in the exceptional U case. -/
namespace FrontierResearch.SinglePairing
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleValid
open SingleHead (Hit hit_ap hit_closed transport hit_step)
open SingleStation (Network action)
open SingleYield (ap lift)
open SingleWord (net form rule)
open SingleShape (dot)

theorem stack_hit (h : Hit c p) (l : List Raw) : Hit c (stack p l) := by
  induction l generalizing p with
  | nil => exact h
  | cons _ _ ih => exact ih (hit_ap h _)

theorem back (v : Path c p q) (h : Hit c q) : Hit c p := by
  induction v with
  | done => exact h
  | more m _ ih => exact (hit_step m).mpr (ih h)

theorem pair (s : Network) (i : Valid s.c t) (j : Valid s.c (a ⋄ y))
    (v : Valid s.c a) (n : ¬ Path s.c a F) : ¬¬ Valid s.c (t ⋄ (a ⋄ y) ⋄ a) := by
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
    refine .late ⟨1,back (lift u [a ⋄ y,a,X]) ?_⟩
    apply (hit_step (action s _ _ _)).mpr
    obtain ⟨l,g,b,_,_⟩ := SingleStation.first s (a ⋄ y) X
    rw [b,stack]
    have h : Hit s.c (a ⋄ y) := ⟨_,e,rfl⟩
    exact stack_hit (transport (hit_closed _) h (.ap .same (.win (stack_hit h l)))) g

def copies (m : Nat) := List.replicate m dot

theorem add (i : Valid c t) (v : Valid c a) (n : ¬ Path c a F) (m : Nat) :
    Valid c (stack t (SingleWord.fill a (copies m))) := by
  induction m generalizing t with
  | zero => exact i
  | succ m ih => exact ih (SingleValid.apply i v n)

theorem ok (m r : Nat) (w : SingleWord.Word)
    (h : ∀ a z, ∃ y, form a z w = a ⋄ y)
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
  obtain ⟨y,f⟩ := h a z
  rw [f] at t no
  exact pair s (add i v n m) t v n (fun d => no (add d v n r))

end FrontierResearch.SinglePairing
