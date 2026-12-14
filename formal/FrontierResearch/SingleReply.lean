import FrontierResearch.SingleLaunch

/-! Summarize the input to a free K or U by four slots. This interface applies to the three different positive leading counts. -/
namespace FrontierResearch.SingleReply
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck SingleLayout SingleDispatch SingleDesign
open SingleBands (Short)
open SingleBackSlots (coeff)

structure Hits (s : Spec) (l : Terms) : Prop where
  nextK : ∃ a, Hit l (n s + loc s + 1) a ∧ Conv a (coeff s (x s))
  nextU : ∃ a, Hit l (n s + prior s) a ∧ SingleMiddle.Useful s (y s) a

structure Reply (s : Spec) (f : T 1) (l : Terms) : Prop where
  count : l.length = countK s+2
  tail : Last l f
  start : SingleFront.Front s (c s) (b s) l
  hits : ¬ Short s → Hits s l

variable {s : Spec} {f : T 1} {l : Terms}

theorem two (a : Reply s f l) : ∃ w t, l = c s :: w :: t := by
  have r := a.count
  obtain ⟨w,w1,t,u⟩ := SingleDeck.two (l := l) (by omega)
  obtain ⟨z,e⟩ := a.start.at0
  rw [List.drop_zero,u] at e
  rw [(List.cons.inj e).1] at u
  exact ⟨_,_,u⟩

theorem answerK (a : Reply s f l) (v : ¬ Short s) : Conv (app k l) (op s ⬝ f) := by
  obtain ⟨w,t,rfl⟩ := two a
  have b := gapK s v
  have q := a.count
  rw [List.length_cons,List.length_cons] at q
  obtain ⟨d,g,u⟩ := (a.hits v).nextK
  have t1 := trim s
  have e : Hit t (skipN s) d := cut (d := 2) g (by omega)
  refine (lift (k_two (c s) w) t).trans (SingleDispatch.select s (y s) e (by omega) ?_ ?_)
  · exact lastOne (lastOne a.tail (by rw [List.length_cons];omega)) (by omega)
  · rw [show t.length = countK s by omega]
    exact u

theorem answerShort (a : Reply s f l) (v : Short s) : Conv (app (op s) l) (op s ⬝ f) := by
  obtain ⟨w,t,rfl⟩ := two a
  have q := a.count
  rw [List.length_cons,List.length_cons] at q
  have r : 2 ≤ countK s := by
    have := s.two
    rw [countK,if_pos v.1];omega
  obtain ⟨z,t,rfl⟩ := nonempty (l := t) (by omega)
  rw [List.length_cons] at q
  obtain ⟨l,h⟩ := a.start.short v
  rw [List.drop_succ_cons,List.drop_zero] at h
  have p := (List.cons.inj h).1
  have d := lastOne (lastOne (lastOne a.tail (by simp)) (by simp)) (by omega)
  rw [p,app]
  refine (reduce _ _ _ _ _).trans ?_
  unfold Short at v
  rw [SingleDesign.b,if_pos v]
  exact leave (n := countK s+M s) (p := op s) (keepOne (op s ⬝ c s) (keep (add s (c s) z) d))
    (by rw [List.length_cons,List.length_append,sum];omega)

theorem answerNormal (a : Reply s f l) (v : ¬ Short s) : Conv (app (op s) l) (op s ⬝ f) := by
  obtain ⟨w,t,rfl⟩ := two a
  have q := a.count
  rw [List.length_cons,List.length_cons] at q
  have r := gapK s v
  obtain ⟨z,t,rfl⟩ := nonempty (l := t) (by omega)
  rw [List.length_cons] at q
  obtain ⟨e,j,l,h⟩ := a.start.normal v
  rw [List.drop_succ_cons,List.drop_zero] at h
  have p := (List.cons.inj h).1
  have d := lastOne (lastOne (lastOne a.tail (by simp)) (by simp)) (by omega)
  obtain ⟨p1,i,g⟩ := (a.hits v).nextU
  have b := index s
  have o := lo s
  have len := trim s
  have m := area s
  have u := hi s
  have f1 : Hit t (n s+prior s-3) p1 := cut (d := 3) i (by omega)
  let q1 := e ++ (add s (c s) z ++ t)
  have a1 : q1.length = countU s := by
    unfold q1 countU
    rw [List.length_append,List.length_append,sum,j]
    omega
  have a2 : Hit q1 (skipN s) p1 :=
    left e (left (add s (c s) z) f1 (m := M s+1+(n s+prior s-3)) (by rw [sum])) (by rw [j];omega)
  rw [p,app]
  refine (reduce _ _ _ _ _).trans ?_
  rw [← append]
  exact special s (y s) a2 (by rw [a1,countU];omega) (keep _ (keep _ d)) g (by rw [a1];rfl)

theorem answerU (a : Reply s f l) : Conv (app (op s) l) (op s ⬝ f) := by
  by_cases e : s.m = 1 ∧ s.J = 1
  · exact answerShort a e
  · exact answerNormal a e

end FrontierResearch.SingleReply
