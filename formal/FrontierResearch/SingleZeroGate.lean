import FrontierResearch.SingleZeroExit

/-! The appender supplying the exit has a fixed length. The skip in its selected slot is chosen after this length is known. -/
namespace FrontierResearch.SingleZeroGate
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordList (emit sizeE)
open SingleBlankBase (Layers)
open SingleLength (Added before)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
variable {v : Layers}
open SingleZeroPeel (state)
open SingleZeroFrame (Frame index payload late)
variable {b : Frame s}
open SingleZeroList (start)
open SingleDualList (pick)
open SingleZeroResponse (Sends Response respond)
open SingleZeroExit (Gate debt rest)

theorem past (w : Hit l i (pad j z)) (g : Hit l (i+2+j) x)
    (v : i+2+j+1+n=l.length) : Added (z ⬝ x) n (app (pad i k) l) := by
  have a := pick w (by omega)
  have t := SingleDeck.discard z (l.drop (i+2)) (d := j) (by rw [List.length_drop];omega)
  obtain ⟨p,g⟩ := g
  have r := congrArg List.length g
  rw [List.length_drop,List.length_cons] at r
  rw [List.drop_drop,g] at t
  rw [show n=p.length by omega]
  exact before (count _ p) (a.trans t)

theorem pass (d : Gate b) (r : Response b x f l) :
    Added x (debt b) (app d.g l) := by
  have m := r.len
  have q := d.length
  obtain ⟨u,e⟩ := SingleDualList.head (SingleZeroList.first r.table)
  have t := r.out
  have := late b
  have := b.room
  rw [e] at t m ⊢
  rw [List.length_cons] at m
  have h : Hit u (index b-1) (payload b x) := by
    rw [show index b=index b-1+1 by omega] at t
    exact t
  apply before _ (SingleList.take (d.appends (start b)) u)
  apply SingleZeroExit.exit
  exact past (SingleSpot.right _ d.atExit)
    (SingleSpot.left _ h (by unfold SingleZeroExit.skip;omega))
    (by rw [List.length_append];unfold SingleZeroExit.skip rest;omega)

theorem hit (d : Gate b) (u : Sends b x f) :
    Added x (debt b) (state s f ⬝ d.g) := by
  obtain ⟨_,g,r⟩ := respond u d.g
  exact before (pass d r) g

def costG (d : Gate b) := J s*d.list.length+D s

theorem countG (d : Gate b) (x : T 1) : Added x (costG d) (spell d.g x s.w) := by
  have r := count x (emit d.g d.list s.w)
  rw [sizeE] at r
  exact before r (SingleWordList.read d.appends _ _)

end FrontierResearch.SingleZeroGate
