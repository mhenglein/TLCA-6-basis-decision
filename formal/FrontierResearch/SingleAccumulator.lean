import FrontierResearch.SingleCycles

/-! The adjusted lift sends one list of J consecutive blocks, followed by the payload. Opening a call of the form F (U d) y keeps the final copy of T. -/
namespace FrontierResearch.SingleAccumulator
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleDeck SingleSpot SingleCycles

def Tval (s : Spec) (ops : Terms) (l z : T 1) :=
  iter (op s ⬝ l) (SingleLine.send s.J ops (op s ⬝ z)) s.J

def payload (s : Spec) (t : Terms) (l z : T 1) :=
  blocks t s.J ++ add s z l ++ copies l (s.R-1)

def N (s : Spec) (h : Nat) := s.J*h+B s

theorem sizeS (s : Spec) (t : Terms) (l z : T 1) : (payload s t l z).length = N s t.length := by
  have := s.two
  rw [payload,List.length_append,List.length_append,width,sum,size,N,B]
  omega

theorem write (s : Spec) {ops t : Terms} (e : Correct s ops) {l : T 1}
    (h : Writes l t) (z : T 1) : Writes (Tval s ops l z) (payload s t l z) := by
  intro x
  have j := SingleInitial.len s l
  have v := SingleInitial.power s l (SingleLine.send s.J ops (op s ⬝ z)) x
  rw [SingleInitial.args,append,SingleGrid.first,app,app] at v
  have u := e (op s ⬝ z) (SingleInitial.prefixList s l) (by unfold SingleCycles.extra; omega)
  rw [payload,append,append]
  refine v.trans (lift ?_ _)
  exact (Conv.ap (.ap u (.refl _)) (.refl _)).trans
    ((SingleGrid.step s.toCounts s.m z _ _).trans (lift (times h _ _) _))

theorem twoAdd (s : Spec) (x y : T 1) : ∃ w t, add s x y = x :: w :: t ∧
    t.length+1 = M s ∧ Last t x := by
  have a := sum s x y
  have b := endAdd s x y
  have g := three s
  rw [start] at a b ⊢
  rw [List.length_cons] at a
  obtain ⟨w,t,e⟩ := nonempty (l := copies x (s.m-1) ++ iter x y s.J :: copies x s.R) (by omega)
  rw [e,List.length_cons] at a
  rw [e] at b
  rw [e]
  exact ⟨w,t,rfl,by omega,lastOne (lastOne b (by rw [List.length_cons];omega)) (by omega)⟩

theorem enter (s : Spec) (f d y : T 1) : ∃ t : Terms,
    t.length+1 = 2*M s ∧ Last t f ∧
    Conv (op s ⬝ f ⬝ (op s ⬝ d) ⬝ y) (app (f ⬝ d) t) := by
  obtain ⟨w,r,e,a,b⟩ := twoAdd s f y
  have v : Conv (op s ⬝ f ⬝ (op s ⬝ d) ⬝ y) (app (op s ⬝ d) (add s f y)) :=
    SingleGrid.step _ _ _ _ _
  rw [e] at v
  have j := v.trans (reduce s d f w r)
  have u := sum s d w
  rw [start,List.length_cons] at u
  rw [start,List.cons_append,app] at j
  exact ⟨_,by rw [List.length_append];omega,keep _ b,j⟩

theorem place (s : Spec) {f : T 1} {t : Terms} (w : Writes f t) (d y : T 1) :
    ∃ r : Terms, r.length+1 = 2*M s ∧ Last r f ∧
      Conv (op s ⬝ f ⬝ (op s ⬝ d) ⬝ y) (app d (t ++ r)) := by
  obtain ⟨r,a,b,g⟩ := enter s f d y
  exact ⟨r,a,b,g.trans (take (w _) _)⟩

end FrontierResearch.SingleAccumulator
