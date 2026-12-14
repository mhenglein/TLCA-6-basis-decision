import FrontierResearch.SingleZeroSelector

/-! Peel the layers of the last stage with the U endpoint. Every newly produced control restores the same state, including the two actual copies of Q at a narrow B. -/
namespace FrontierResearch.SingleZeroPeel
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers Scope B eval rank)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (Acts cost)
open SingleBlankChoice (fixed forward selectAt)
open SingleBlankLayer (width inc acts)
variable {v : Layers}
open SingleZeroSelector (bound sel Same Returns Resets copiesReset reset pop)
open SingleBlankTrigger (fire padded)

def state (s : Spec) (f : T 1) := U s ⬝ f ⬝ f

theorem supply (c : Scope s) (p x z : T 1) :
    Conv (forward s p ⬝ x ⬝ z) (app (x ⬝ p) (copies (fixed s p) (R s))) := by
  rw [repeated]
  exact (fire c _ _ _).trans
    (SingleMany.carry (.ap (.refl _) (padded c p z)) _ _)

theorem narrow (c : Scope s) (r : R s=2) (a : Acts x q) (p : T 1) :
    let y := pad (cost s.w q+rank s) p
    let Q := spell x y s.w
    Conv (B s x ⬝ y) (x ⬝ p ⬝ Q ⬝ Q) := by
  exact (SingleBlankLayer.underTwo c r _ _).trans
    (.ap (.ap (.ap (.refl _) (SingleBlankLayer.prepare c a p)) (.refl _)) (.refl _))

theorem peel (c : Scope s) (f : T 1) (u : Returns s n (state s f)) (v : Layers)
    (e : bound s v ≤ n) (h : Resets (state s f) l) (b : 2 ≤ l.length) :
    Conv (app (eval s f v ⬝ sel s v) l) (state s f) := by
  have m := c.r
  induction v generalizing l with
  | seed =>
    obtain ⟨z,t,rfl⟩ := SingleDeck.nonempty (l := l) (by omega)
    exact (lift (SingleBlankChoice.seed c (U s) f z) _).trans (reset (pop h))
  | one v ih =>
    rw [bound] at e
    obtain ⟨x,z,t,rfl⟩ := SingleDeck.two b
    have q : Conv (U s ⬝ eval s f v ⬝ sel s (.one v) ⬝ x ⬝ z)
        (app (eval s f v ⬝ sel s v) (copies (fixed s (sel s v)) (R s))) :=
      (Conv.ap (SingleBlankChoice.tip c (forward s (sel s v)) _ _) (.refl _)).trans
        (supply c _ _ _)
    have r := u.extra (v := v) (by omega) (SingleZeroSelector.same s v)
    exact (SingleList.take q t).trans
      (ih (by omega) (SingleZeroSelector.join (copiesReset r _) (pop (pop h)))
        (by rw [List.length_append,size];omega))
  | both v ih =>
    rw [bound] at e
    rw [eval,sel,selectAt]
    by_cases a : R s=2
    · rw [if_pos a]
      have g := acts c v f
      have q := narrow c a g (sel s v)
      let P := pad (cost s.w (inc s v)+rank s) (sel s v)
      let Q := spell (eval s f v) P s.w
      have r : Same s v Q := fun z => SingleBlankLayer.withOne g _ z
      have k := copiesReset (u.extra (by omega) r) 2
      exact (lift q l).trans (ih (by omega) (SingleZeroSelector.join k h)
        (by rw [List.length_append,size];omega))
    rw [if_neg a]
    obtain ⟨z,t,rfl⟩ := SingleDeck.nonempty (l := l) (by omega)
    obtain ⟨y,d,j⟩ := SingleBlankLayer.last c (acts c v f) (by omega)
      (pad (width s (inc s v)-1) (forward s (sel s v)))
    have q := (Conv.ap (j.trans (.ap (SingleTail.finish d) (.refl _))) (.refl z)).trans
      (supply c _ _ _)
    have r := u.extra (v := v) (by omega) (SingleZeroSelector.same s v)
    exact (SingleList.take q t).trans
      (ih (by omega) (SingleZeroSelector.join (copiesReset r _) (pop h))
        (by rw [List.length_append,size];omega))

end FrontierResearch.SingleZeroPeel
