import FrontierResearch.SingleZeroResponse

/-! Fire a partial U at a selected position. Uniform padding forwards the final two entries to U, restoring the state. -/
namespace FrontierResearch.SingleZeroApply
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers Scope)
open SingleSpot (Hit)
open SingleDualList (Ends)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
variable {v : Layers}
open SingleZeroPeel (state)
open SingleZeroFrame (Frame H wide)
variable {b : Frame s}
open SingleZeroList (regular)
open SingleZeroEntries (atEnd)
open SingleDualList (useLast)
open SingleZeroResponse (Response)
open SingleDualList (after further)

theorem atSlot (c : Scope s) (p : T 1) (h : Hit l i y) (m : i+2 ≤ l.length) :
    ∃ t, t.length=R s+1 ∧
      Conv (app (U s ⬝ p) (l.drop i)) (app y (t++l.drop (i+2))) := by
  obtain ⟨r,e⟩ := h
  have w := congrArg List.length e
  rw [List.length_drop,List.length_cons] at w
  obtain ⟨z,t,rfl⟩ := SingleDeck.nonempty (l := r) (by omega)
  rw [← List.drop_drop,e]
  exact ⟨_,by rw [SingleWordList.len,SingleBlankBase.noLead c],SingleWordList.go s p y z t⟩

theorem send (r : Response b x f l) (h : Hit l i (regular b i))
    (a : i+4 ≤ H b) (p : T 1) :
    Conv (app (U s ⬝ p) (l.drop i)) (state s f) := by
  have m := r.len
  obtain ⟨t,e,k⟩ := atSlot b.d.toScope p h (by omega)
  apply k.trans
  have v : Ends (l.drop (i+2)) [f,f] := after r.ends (by simp only [List.length_cons,List.length_nil];omega)
  exact SingleDualList.finish (x := U s) (further t v) (by
    rw [List.length_append,e,List.length_drop,List.length_cons,List.length_cons,List.length_nil]
    omega : H b+R s-i-3+[f,f].length=(t++l.drop (i+2)).length)

theorem bare (r : Response b x f l) (h : Hit l (i+1) (regular b (i+1)))
    (a : i+1+4 ≤ H b) :
    Conv (app (pad i (U s)) l) (state s f) := by
  have m := r.len
  apply (SingleDeck.discard _ l (by omega : i ≤ l.length)).trans
  obtain ⟨p,t,e⟩ := SingleDeck.nonempty (l := l.drop i) (by rw [List.length_drop];omega)
  have v := send r h a p
  rw [← List.drop_drop,e] at v
  rw [e]
  exact v

theorem part (r : Response b x f l) (h : Hit l i (regular b i))
    (a : i+4 ≤ H b) (p : T 1) :
    Conv (app (pad i (U s ⬝ p)) l) (state s f) := by
  have m := r.len
  exact (SingleDeck.discard _ _ (by omega : i ≤ l.length)).trans (send r h a p)

theorem onK (r : Response b x f l) : Conv (app k l) (state s f) := by
  have m := r.len
  have := wide b
  obtain ⟨p,z',t,e⟩ := SingleDeck.two (l := l) (by omega)
  have h := SingleZeroList.first r.table
  obtain ⟨_,u⟩ := h
  rw [e,List.drop_zero] at u
  have v := (List.cons.inj u).1
  have z := SingleSpot.cut (atEnd r.table) (d := 2) (m := b.a) (by omega)
  have q := useLast (j := H b-b.a-6) z (after r.ends (by simp only [List.length_cons,List.length_nil];omega))
    (by rw [List.length_drop,List.length_cons,List.length_cons,List.length_nil];omega)
  rw [e] at q ⊢
  rw [v]
  exact (lift (k_two _ _) _).trans q

end FrontierResearch.SingleZeroApply
