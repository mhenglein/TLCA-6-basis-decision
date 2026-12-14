import FrontierResearch.SingleZeroPeel

/-! The receiver uses the first of the final U controls as a trigger. The remaining copies and the repeated fixed selector provide the spare slots for peeling. -/
namespace FrontierResearch.SingleZeroReceive
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good)
open SingleBlankBase (Layers Data B eval)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleZeroFlow (Can)
open SingleOneTail (base)
open SingleBlankChoice (forward oldForward)
variable {v : Layers}
open SingleZeroSelector (bound sel Returns copiesReset reset)
open SingleZeroFlow (stage combine)
open SingleZeroPeel (state supply peel)
variable {A : T 1 → T 1}

def endAt (d : Data s) : T 1 := forward s (sel s d.v)

theorem receive (d : Data s) (f : T 1) (r : Returns s (bound s d.v) (state s f)) :
    Conv (app (endAt d ⬝ eval s f d.v) (copies (U s) (R s))) (state s f) := by
  have q := r.extra (Nat.le_refl _) (SingleZeroSelector.same s d.v)
  have j := r.ordinary (p := U s) (.inr (.inl rfl))
  rw [R,SingleList.first,app]
  apply (SingleList.take (supply d.toScope (sel s d.v) (eval s f d.v) (U s)) _).trans
  apply peel d.toScope f r _ (Nat.le_refl _)
  · exact SingleZeroSelector.join (copiesReset q _) (copiesReset j _)
  rw [List.length_append,size,size]
  have := d.r
  omega

theorem pack (d : Data s) (u : Can s A)
    (r : ∀ x, Returns s (bound s d.v) (state s (A x))) :
    ∃ a, Good s a ∧ ∀ x, Conv (a ⬝ x) (state s (A x)) := by
  obtain ⟨B,v,b⟩ := SingleZeroCorrect.correct d d.t
  obtain ⟨t,h⟩ := combine u v
  have o : Good s (endAt d) := oldForward (SingleZeroSelector.old _ _)
  obtain ⟨p,z,f⟩ := (stage s).2 o
  obtain ⟨a,k,g⟩ := h.2 z
  refine ⟨a,k,fun x => ?_⟩
  have w := f (B (A x))
  simp only [SingleBlankBase.writes d] at w
  have i := b (d.adds (B (A x)))
  have e : Conv (eval s (base s d.a (B (A x))) d.v) (eval s (A x) d.v) := by
    induction d.v with
    | seed => exact .ap (.refl _) i
    | one _ ih => exact .ap (.refl _) ih
    | both _ ih => exact .ap (.ap (.refl _) ih) (.refl _)
  have l := w.trans ((lift (.ap (.refl _) e) _).trans (receive d _ (r x)))
  exact (g x).trans ((lift l _).trans (reset fun _ m => (r x).ordinary (h.1 _ m)))

end FrontierResearch.SingleZeroReceive
