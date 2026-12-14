import FrontierResearch.SingleDualList

/-! Two short ways to reach programmed entries, starting with another U or with a fixed appender. -/
namespace FrontierResearch.SingleDualJump
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleDualBase
open SingleWordList (H oldH runW)
open SingleLength (Added merge before)
open SingleSeries (old_pad)
open SingleSpot (Hit Last)
variable {w : Word} {a0 : Option Word}

open SingleDualList (pick useMore)

theorem firstHead (v : Writes a l) (h : Hit t 0 y) :
    Conv (app a t) (app y (l++t.drop 1)) := by
  obtain ⟨r,rfl⟩ := SingleDualList.head h
  exact SingleList.take (v y) r

theorem double (d : Case s) (h : Hit t 0 (U s ⬝ p)) (a : 2 ≤ i)
    (b : Hit t i x) (c : i+2≤t.length) :
    Conv (app (U s ⬝ pad (i+2) k) t) (app x (t.drop (i+2))) := by
  obtain ⟨r,rfl⟩ := SingleDualList.head h
  rw [List.length_cons] at c
  obtain ⟨y,r,rfl⟩ := SingleDeck.nonempty (l := r) (by omega)
  rw [List.length_cons] at c
  let Q : T 1 := pad (i+2) k
  let a' := spell p (spell Q y s.w) s.w
  let u := [p,a',p,Q]
  have n : u.length=4 := rfl
  have m : Conv (U s ⬝ Q ⬝ (U s ⬝ p) ⬝ y) (app Q u) :=
    (fire d Q _ y).trans (.ap (fire d p _ _) (.refl _))
  have g : Hit r (i-2) x := by
    rw [show i=i-2+2 by omega] at b
    exact b
  have f := pick (SingleSpot.left u g (m := i+2) (by omega)) (by rw [List.length_append,n];omega)
  have eq : (u++r).drop (i+2+2) = ((U s ⬝ p)::y::r).drop (i+2) := by
    rw [show i+2+2=u.length+i by omega,← List.drop_drop,List.drop_left,
      List.drop_succ_cons,List.drop_succ_cons]
  rw [eq] at f
  exact (SingleList.take m r).trans f

theorem expand (d : Case s) (o : Writes a l) (h : Hit t 0 (U s ⬝ pad (i+2) k))
    (head : Hit l 0 (U s ⬝ p)) (a' : 2 ≤ i) (b : Hit l i (pad j x))
    (q : i+3+n=l.length+t.length) (e : n+m=j) :
    Conv (app a t) (pad m x) := by
  have f := firstHead o h
  have p' := SingleSpot.limit h
  have c : (l++t.drop 1).length=l.length+t.length-1 := by
    rw [List.length_append,List.length_drop];omega
  have u := double d (SingleSpot.right (t.drop 1) head) a' (SingleSpot.right _ b) (by omega)
  exact f.trans (u.trans (SingleSpot.extra (by rw [List.length_drop];omega)))

theorem viaU (d : Case s) (o : Writes a l) (h : Hit t 0 (U s ⬝ pad i k))
    (b : Hit l i (pad j x)) (q : i+1+n=l.length+t.length) (e : n+m=j)
    (r : 2 ≤ t.length) :
    Conv (app (U s ⬝ a) t) (pad m x) := by
  obtain ⟨r',rfl⟩ := SingleDualList.head h
  rw [List.length_cons] at q r
  obtain ⟨y,u,rfl⟩ := SingleDeck.nonempty (l := r') (by omega)
  rw [List.length_cons] at q
  let Q : T 1 := pad i k
  let w := spell Q (spell a y s.w) s.w :: Q :: a :: u
  have g := (fire d a (U s ⬝ Q) y).trans (.ap (fire d Q a _) (.refl _))
  have z : Conv (app (U s ⬝ a) ((U s ⬝ Q)::y::u)) (app Q (l++w)) :=
    (lift g u).trans (SingleList.take (o Q) w)
  exact z.trans (useMore (SingleSpot.right _ b) (by
    unfold w;rw [List.length_append,List.length_cons,List.length_cons,List.length_cons];omega) e)

end FrontierResearch.SingleDualJump
