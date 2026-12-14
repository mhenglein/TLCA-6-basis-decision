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

theorem small (v : Layout d l) (w : Writes f (dataList s a l z)) (m : s.m=2) :
    Conv (f ⬝ f) (pad (2*M s-3) (U s)) := by
  obtain ⟨t,r,h⟩ := twice v w
  have := M3 d
  have := Hlow d
  have := Nlow d
  rw [p,if_pos m] at h
  exact h.trans (SingleSpot.extra (by omega))

theorem big (v : Layout d l) (w : Writes f (dataList s a l z)) (m : 3 ≤ s.m) :
    Conv (f ⬝ f) (pad (s.m-3) (A d)) := by
  obtain ⟨t,r,h⟩ := twice v w
  have := M3 d
  have := Hlow d
  have := Nlow d
  rw [p,if_neg (show s.m ≠ 2 by omega)] at h
  exact h.trans (SingleSpot.extra (by omega))

theorem main (v : Layout d l) (h : Writes a l)
    (w : Writes f (dataList s a l z)) (x : T 1) :
    Conv (U s ⬝ f ⬝ (U s ⬝ a) ⬝ x) (U s ⬝ f) := by
  obtain ⟨r,b,q,g⟩ := place d w a x
  have m := M3 d
  have u := Nlow d
  have i := Hlow d
  have k := B4 d
  let t := dataList s a l z
  have sizeT : t.length=N d := length v _ _
  obtain ⟨j,e⟩ : ∃ j, t = c d :: j := by
    obtain ⟨_,u⟩ := begins v a z
    exact ⟨_,u⟩
  have jlen : j.length+1=N d := by rw [e,List.length_cons] at sizeT;exact sizeT
  have hit : Hit t (N d-d.h+(M s+1)) (late d) := lateHit v a z
  rw [e] at hit
  have mid : Hit j (N d-d.h+M s) (late d) := hit
  have pos : Hit (l ++ (j ++ r)) (skipN d) (late d) :=
    SingleSpot.left _ (SingleSpot.right _ mid) (by rw [v.length,skipN];omega)
  have head : Hit l 0 (c d) := by obtain ⟨_,b⟩ := v.start;exact ⟨_,b⟩
  have n : (l ++ (j ++ r)).length = d.h+N d+2*M s-2 := by
    rw [List.length_append,List.length_append,v.length];omega
  have f' : skipN d+2 < (l ++ (j ++ r)).length := by rw [n,skipN];omega
  change Conv _ (app a (t ++ r)) at g
  rw [e,List.cons_append,app] at g
  refine g.trans ((SingleList.take (h _) (j ++ r)).trans
    ((select d (SingleSpot.right _ head) pos (Nat.le_of_lt f')).trans ?_))
  exact SingleSpot.leave (SingleSpot.after (SingleSpot.keep l (SingleSpot.keep j q)) f')
    (by rw [List.length_drop,n,skipN];omega)

theorem adjust (v : Layout d l) (w : Writes f (dataList s a l z)) (x : T 1) :
    Conv (U s ⬝ f ⬝ (U s ⬝ SingleWordAdjust.P d.b) ⬝ x) (U s ⬝ f) := by
  obtain ⟨r,b,q,g⟩ := place d w (SingleWordAdjust.P d.b) x
  have m := M3 d
  have u := Nlow d
  have i := Hlow d
  have k := B4 d
  let t := dataList s a l z
  have sizeT : t.length=N d := length v _ _
  have hit : Hit t (M s) (y d) := firstHit _ _ _ v.atY
  have n : (t++r).length=N d+2*M s-1 := by rw [List.length_append,sizeT];omega
  obtain ⟨j,e⟩ := SingleSpot.right r hit
  have jl := congrArg List.length e
  rw [List.length_drop,n,List.length_cons] at jl
  have endJ := SingleSpot.after (SingleSpot.keep t q) (n := M s) (by omega)
  rw [e] at endJ
  have f' := SingleSpot.lastOne endJ (by omega)
  obtain ⟨l,h,c⟩ := unpack (SingleWordAdjust.adds d.v d.b.headed (y d))
  have s' := SingleDeck.discard d.b.a (t++r) (d := M s) (by omega)
  rw [e,app] at s'
  refine g.trans (s'.trans ((SingleList.take c j).trans ?_))
  exact SingleSpot.leave (SingleSpot.keep l f') (by rw [List.length_append,h];omega)

end FrontierResearch.SingleWordSelector
