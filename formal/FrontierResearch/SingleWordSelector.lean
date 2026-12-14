import FrontierResearch.SingleWordPayload

/-! Select a programmed slot and discard its successor. Preserve the final slot for a reset, or retain some padding for the next call. -/
namespace FrontierResearch.SingleWordSelector
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWordConfig SingleWordPayload
open SingleSpot (Hit Last)
open SingleLength (merge)
variable {s : Spec} {d : Config s} {l t : Terms} {a z x f : T 1}

theorem select (d : Config s) (b : Hit l 0 (c d)) (h : Hit l (skipN d) x)
    (g : skipN d+2 ≤ l.length) :
    Conv (app (c d) l) (app x (l.drop (skipN d+2))) := by
  have m := M3 d
  have q : 2 ≤ skipN d := by unfold skipN;omega
  obtain ⟨r,u⟩ := b
  rw [List.drop_zero] at u
  subst l
  rw [List.length_cons] at g
  obtain ⟨y,r,rfl⟩ := SingleDeck.nonempty (l := r) (by omega)
  have e := merge (SingleWordStock.two (Q d) (Q d) (Q d))
    (SingleWordStock.double d.v.wide (Q d) (Q d) y)
  obtain ⟨t,i,b⟩ := unpack e
  have j : t.length=2*M s := by
    unfold SingleWordStock.B SingleWordStock.N at i
    unfold M
    omega
  let l := c d :: y :: r
  have l' : r = l.drop 2 := rfl
  have l0 : skipN d+2 ≤ l.length := g
  have w : Conv (app (c d) l) (app (Q d) (t ++ r)) := SingleList.take b r
  have z : skipN d+2*M s-2 = t.length+(skipN d-2) := by omega
  have a := SingleDeck.discard (d := skipN d-2) k r (by
    rw [List.length_cons] at g;omega)
  rw [l',List.drop_drop,show 2+(skipN d-2)=skipN d by omega] at a
  have f : Conv (app (Q d) (t ++ r)) (app k (l.drop (skipN d))) := by
    unfold Q
    rw [z,SingleLength.pad_add]
    exact (skip _ (s := t) rfl r).trans a
  refine w.trans (f.trans ?_)
  obtain ⟨v,p⟩ := h
  change l.drop (skipN d) = x :: v at p
  have i := congrArg List.length p
  rw [List.length_drop,List.length_cons (a := x)] at i
  obtain ⟨u,v,rfl⟩ := SingleDeck.nonempty (l := v) (by omega)
  change Conv _ (app x (l.drop (skipN d+2)))
  rw [← List.drop_drop,p]
  exact lift (k_two _ _) v

theorem twice (v : Layout d l) (w : Writes f (dataList s a l z)) :
    ∃ r : Terms, r.length=N d-(M s+2)-1 ∧ Conv (f ⬝ f) (app (p d) r) := by
  let t := dataList s a l z
  have b : t.length=N d := length v _ _
  have m := M3 d
  have q := B4 d
  have g := Hlow d
  have h := Nlow d
  have j : Hit t (M s+1) (p d) := firstHit _ _ _ v.atP
  obtain ⟨r,e⟩ : ∃ r, t = c d :: r := by
    obtain ⟨_,u⟩ := begins v a z
    exact ⟨_,u⟩
  have j0 : Hit t 0 (c d) := ⟨_,e⟩
  have n : r.length+1=N d := by rw [e,List.length_cons] at b;exact b
  have r0 : Hit r (M s) (p d) := by rw [e] at j; exact j
  have u : Hit (t ++ r) (skipN d) (p d) :=
    SingleSpot.left t r0 (by rw [b,skipN])
  have y := select d (SingleSpot.right _ j0) u (by rw [List.length_append,b,skipN];omega)
  have t' : Conv (f ⬝ f) (app f t) := w _
  rw [e,app] at t'
  refine ⟨_,?_,t'.trans ((SingleList.take (w (c d)) r).trans y)⟩
  have k : (List.drop (skipN d+2) (t++r)).length = N d-(M s+2)-1 := by
    rw [List.length_drop,List.length_append,b,skipN];omega
  exact k

end FrontierResearch.SingleWordSelector
