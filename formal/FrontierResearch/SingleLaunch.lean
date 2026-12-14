import FrontierResearch.SingleDesign

/-! Self-application, entry and phase resets. Only the payload equation of f is used. -/
namespace FrontierResearch.SingleLaunch
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck SingleLayout SingleDispatch SingleDesign
open SingleAdjacent (Reset)
open SingleAccumulator (place)

variable {s : Spec} {z f : T 1}

theorem tt (a : Writes f (dataList s z)) : Conv (f ⬝ f) (out s) := by
  obtain ⟨t,q⟩ := (front s z).at0
  rw [List.drop_zero] at q
  have g := a f
  rw [q,app] at g
  have w := g.trans (take (a _) _)
  have u := size s z
  have j := u
  rw [q,List.length_cons] at j
  have r : (dataList s z ++ t).length = 2*n s-1 := by rw [List.length_append,u];omega
  have m := lo s
  have v := trim s
  have i := inFirst s z (layout s).tt
  rw [q] at i
  have e := cut i (d := 1) (m := loc s-1) (by omega)
  change Hit t _ _ at e
  have y := left (dataList s z) e (m := skipN s) (by rw [u];omega)
  obtain ⟨l,b,_,_,k⟩ := fire s (SingleDesign.y s) y (by rw [r]; exact (gap s).1)
  rw [r] at b
  exact w.trans (k.trans (erase _ l b))

theorem init (a : Writes f (dataList s z)) (u : T 1) :
    Reset (op s ⬝ f) (op s ⬝ main s) u := by
  obtain ⟨t,q⟩ := (front s z).at0
  rw [List.drop_zero] at q
  obtain ⟨r,b,v,w⟩ := place s a (main s) u
  rw [q,List.cons_append,app] at w
  have j := size s z
  rw [q,List.length_cons] at j
  let l := list s ++ (t ++ r)
  have g : l.length = countV s := by
    rw [show l = _ ++ _ from rfl,List.length_append,List.length_append,(layout s).width,countV]
    omega
  have i := late s z
  rw [q] at i
  have m := lo s
  have o := area s
  have e := cut i (d := 1) (m := n s+loc s-h s-1) (by omega)
  have d := trim s
  have p : Hit l (skipN s) (SingleDesign.v s) :=
    left (list s) (right r e) (by rw [(layout s).width];omega)
  exact w.trans ((take (wMain s _) _).trans
    (SingleDispatch.select s (y s) p (by rw [g];exact (gap s).2) (keep _ (keep _ v))
      (by rw [g]; exact .refl _)))

theorem phase (a : Writes f (dataList s z)) (q : SingleCycles.Strict s) (e : Nat) (u : T 1) :
    Reset (op s ⬝ f) (SingleBack.top s e) u := by
  have j := q.1
  have i := (front s z).shift q
  have t := limit i
  obtain ⟨r,h,v,w⟩ := place s a (SingleBack.D s e (s.J-1)) u
  let d := SingleBack.D s e (s.J-2)
  have r1 : s.J-1 = s.J-2+1 := by omega
  rw [r1,SingleBack.D] at w
  have g := w.trans (discard (op s ⬝ d) (dataList s z ++ r)
    (d := M s) (by rw [List.length_append];omega))
  have b := three s
  have m := size s z
  have t0 := lo s
  have t1 := hi s
  have t2 := area s
  have k := right r i
  obtain ⟨l,a1⟩ := k
  have a2 := congrArg List.length a1
  rw [List.length_drop,List.length_append,List.length_cons,m] at a2
  obtain ⟨w1,l,rfl⟩ := nonempty (l := l) (by omega)
  rw [List.length_cons] at a2
  have vl := after (n := M s) (keep (dataList s z) v) (by rw [List.length_append];omega)
  rw [a1] at vl g
  have p := lastOne (lastOne vl (by rw [List.length_cons];omega)) (by omega)
  have z1 : ¬ (s.m = 1 ∧ s.J = 1) := by rintro ⟨_,z2⟩;omega
  rw [SingleBack.top,r1,SingleBack.D]
  refine g.trans ((reduce _ _ _ _ _).trans ?_)
  rw [SingleDesign.b,if_neg z1]
  clear z1
  exact leave (p := op s) (n := n s+2*M s-3) (keep (add s d w1) p)
    (by rw [List.length_append,sum];omega)

end FrontierResearch.SingleLaunch
