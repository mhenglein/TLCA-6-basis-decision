import FrontierResearch.SingleRackConfig

/-! Control with U applied to any parameter and the twice-used selector. -/
namespace FrontierResearch.SingleRackSelect
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleRackConfig
open SingleSpot (Hit Last)
variable {d : Config s}

open SingleRackStart (slot)

theorem enter (d : Config s) (f p x : T 1) : ∃ t : Terms,
    t.length+1=2*M s ∧ Last t f ∧
    Conv (U s ⬝ f ⬝ (U s ⬝ p) ⬝ x) (app (f ⬝ p) t) := by
  let r := spell p (spell f x s.w) s.w :: copies p (R s)
  refine ⟨r ++ copies f (R s),?_,SingleSpot.keep _ (SingleSpot.many _ (Nat.succ_pos _)),?_⟩
  · rw [List.length_append,show r.length=R s+1 by unfold r;rw [List.length_cons,size],size]
    have := d.v.one
    unfold M R
    omega
  exact (slot d.v.one f _ x).trans (SingleList.take (slot d.v.one p f _) _)

theorem place (d : Config s) (h : Writes f t) (p x : T 1) : ∃ r : Terms,
    r.length+1=2*M s ∧ Last r f ∧ Conv (U s ⬝ f ⬝ (U s ⬝ p) ⬝ x) (app p (t ++ r)) := by
  obtain ⟨r,b,q,g⟩ := enter d f p x
  exact ⟨r,b,q,g.trans (SingleList.take (h _) _)⟩

theorem select (d : Config s) (b : Hit l 0 (c d)) (h : Hit l (skipN d) x)
    (g : skipN d+2 ≤ l.length) :
    Conv (app (c d) l) (app x (l.drop (skipN d+2))) := by
  have m := M3 d
  have q : 2 ≤ skipN d := by have := d.lo; unfold skipN;omega
  obtain ⟨r,u⟩ := b
  rw [List.drop_zero] at u
  subst l
  rw [List.length_cons] at g
  obtain ⟨y,r,rfl⟩ := SingleDeck.nonempty (l := r) (by omega)
  obtain ⟨a,i,_,h'⟩ := enter d (Q d) (Q d) y
  let t := Q d :: a
  have j : t.length=2*M s := i
  let l := c d :: y :: r
  have l' : r = l.drop 2 := rfl
  have l0 : skipN d+2 ≤ l.length := g
  have w : Conv (app (c d) l) (app (Q d) (t ++ r)) := SingleList.take (s := t) (y := Q d) h' r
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


theorem twice {third : T 1} (v : Marks d t third) (w : Writes f t) :
    Conv (f ⬝ f) (pad (R s-2) (U s)) := by
  have b := v.size
  have m := M3 d
  have g := d.room
  have k := d.lo
  have j := d.big
  unfold B at j
  have h := d.two
  have s0 := v.pick
  obtain ⟨r,e⟩ : ∃ r, t = c d :: r := by
    obtain ⟨_,u⟩ := v.start
    exact ⟨_,u⟩
  have j0 : Hit t 0 (c d) := ⟨_,e⟩
  have n : r.length+1=d.n := by rw [e,List.length_cons] at b;exact b
  have r0 : Hit r (d.u-2) (atU d) := by
    rw [e,show d.u-1=d.u-2+1 by omega] at s0
    exact s0
  have u : Hit (t ++ r) (skipN d) (atU d) :=
    SingleSpot.left t r0 (by rw [b,skipN];omega)
  have y := select d (SingleSpot.right _ j0) u (by rw [List.length_append,b,skipN];omega)
  have t' := w f
  rw [e,app] at t'
  refine t'.trans ((SingleList.take (w (c d)) r).trans (y.trans ?_))
  exact SingleSpot.extra (by rw [List.length_drop,List.length_append,b];omega)

theorem constK {third : T 1} (v : Marks d t third) (w : Writes f t) (x : T 1) :
    Conv (U s ⬝ f ⬝ k ⬝ x) (U s ⬝ f) := by
  have j := d.two
  have r : R s = (R s-2+1)+1 := by omega
  refine (slot d.v.one f k x).trans ((lift (k_two _ _) _).trans ?_)
  rw [r,first,app,SingleList.final]
  exact (lift (twice v w) _).trans (skip _ (size _ _) _)

end FrontierResearch.SingleRackSelect
