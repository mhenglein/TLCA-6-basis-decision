import FrontierResearch.SingleStation

/-! A sufficient obstruction. When a closed operator exposes the marked head it either reduces to U or leaves an argument on that head after two further operands. -/
namespace FrontierResearch.SingleNetwork
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleSeen (Seen Shows)
open SingleYield SingleStation
open LastBlock (basis)

theorem unmarked (v : old p) (m : Every old l) : old (stack p l) := by
  induction l generalizing p with
  | nil => exact v
  | cons x t ih => exact ih ⟨v,(pop m).1⟩ (pop m).2

theorem join (a : Every old l) (b : Every old t) : Every old (l ++ t) := by
  intro z h
  rcases List.mem_append.mp h with e | e
  · exact a z e
  · exact b z e

theorem visible (s : Network) (e : Bound s) (p : Raw) (l : List Raw)
    (a : old p) (u : Every old l) (v : Seen s.c (stack (p ⋄ X) l) n) : Kind s.c p := by
  induction n using Nat.strongRecOn generalizing p l with
  | ind n ih =>
    rcases classify s.c p with ⟨_,_,g⟩ | ⟨_,g⟩ | tag
    · obtain ⟨_,t⟩ := SingleSeen.neutralStack (.arg g) l
      exact (SingleSeen.not_old a (SingleSeen.stackHead (p ⋄ X) l (SingleSeen.neutral t v))).elim
    · obtain ⟨i,rfl,b⟩ := SingleSeen.remove (stack_step (.left g) l) v
      exact back g (ih i (Nat.lt_succ_self _) _ l (step_old g a) u b)
    cases tag with
    | k => exact .inl (goodK _)
    | k1 =>
      obtain ⟨_,_,h⟩ := SingleSeen.remove (stack_step .k l) v
      exact (SingleSeen.unmarked a.2 u h).elim
    | u => exact .inr .done
    | u1 => exact .inl (goodOne _ _)
    | @u2 p q =>
      obtain ⟨i,rfl,h⟩ := SingleSeen.remove (stack_step (s.move p q X) l) v
      rw [← stack_append] at h
      have hp : old p := a.1.2
      have ho := unmarked a.2 (s.leading hp)
      have hu := push hp (join (s.trailing hp) u)
      have box : Store (p ⋄ X) (stack q (s.before p) ⋄ s.middle p X) := .ap (.plain ho) (s.marked hp)
      have w : Seen s.c (stack (stack q (s.before p) ⋄ s.middle p X)
          (p :: (s.after p ++ l))) i := h
      obtain ⟨r,j,b,c,f⟩ := SingleSeen.extract w (apply_old box hu)
      obtain ⟨m,d,g⟩ := SingleFreeze.shorter w ho hu
      exact .inl (transfer s e p q (ih j (by omega) _ r hp b f) (ih m (by omega) _ _ ho hu g))

theorem blocked (s : Network) (e : Bound s) : ¬ Complete (basis s.c) := by
  intro h
  obtain ⟨p,q,v⟩ := SingleVisible.need h
  obtain ⟨i,g⟩ := count (v F F)
  have o : old F := by intro t; cases t
  rcases visible s e p [F,F] q (push o (push o (nil _))) (SingleSeen.bare g) with a | a
  · exact noBare (a X F F) (v F F)
  · have u := SingleArity.trans (lift a [X,F,F]) (Path.more (action s X F F) .done)
    have b : Path s.c (stack F (supply s X F)) X := by
      have j := SingleVisible.switch (SingleVisible.eqn u) (l := []) (v F F)
      exact j
    obtain ⟨_,z⟩ := SingleSeen.neutralStack (i := some none) .base (supply s X F)
    obtain ⟨_,d⟩ := count b
    cases SingleFreeze.falseHead z (SingleSeen.neutral z (SingleSeen.bare d))

end FrontierResearch.SingleNetwork
