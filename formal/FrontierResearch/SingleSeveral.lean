import FrontierResearch.SingleFew

/-! Three or more leading copies. The (m−3)-fold padding of A returned by f f consumes exactly the excess. -/
namespace FrontierResearch.SingleSeveral
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck SingleLayout SingleDesign
open SingleAdjacent (Reset)
open SingleBackSlots (coeff)

variable {s : Spec} {z f : T 1}

theorem collapse (a : Writes f (dataList s z)) (e : 3 ≤ s.m) (t : Terms) :
    Conv (app (f ⬝ f) (copies f (s.m-3) ++ t)) (app (A s) t) := by
  have i := SingleLaunch.tt a
  rw [out,if_neg (by omega),if_neg (by omega)] at i
  exact (lift i _).trans (skip _ (SingleList.size _ _) _)

theorem manyK (a : Writes f (dataList s z)) (e : 3 ≤ s.m) (v : T 1) :
    Conv (op s ⬝ f ⬝ k ⬝ v) (app v (SingleSecondList.many s f z)) := by
  have q := SingleGrid.step s.toCounts s.m f k v
  have eq : copies f s.m = f :: f :: f :: copies f (s.m-3) := by
    rw [both _ (by omega),once _ (by omega),Nat.sub_sub]
  rw [eq,List.cons_append,List.cons_append,List.cons_append,app,app] at q
  rw [SingleSecondList.many,append,append]
  refine q.trans ((lift (k_two f f) _).trans ((collapse a e _).trans ?_))
  exact lift ((wA s _).trans (lift (times a _ _) _)) _

theorem aux (a : Writes f (dataList s z)) (l : Terms) (h1 : l.length = B s) (q : Last l f) :
    Conv (app (A s ⬝ f) l) (op s ⬝ f) := by
  obtain ⟨t,e⟩ := (layoutA s).head.at0
  rw [List.drop_zero] at e
  have hh := (layoutA s).width
  rw [e,List.length_cons] at hh
  have u := take (wA s f) l
  rw [e,List.cons_append,app] at u
  have b := take (a (other s)) (t ++ l)
  have := hi s
  exact u.trans (b.trans (leave (p := op s) (n := n s+h s+B s-2) (keep _ (keep _ q))
    (by rw [List.length_append,List.length_append,SingleDesign.size];omega)))

theorem manyU (a : Writes f (dataList s z)) (e : 3 ≤ s.m) (v : T 1) :
    Reset (op s ⬝ f) (op s) v := by
  let t := copies f (s.m-3) ++ iter f v s.J :: copies f s.R
  have q := SingleGrid.step s.toCounts s.m f (op s) v
  have eq : copies f s.m = f :: f :: f :: copies f (s.m-3) := by
    rw [both _ (by omega),once _ (by omega),Nat.sub_sub]
  rw [eq,List.cons_append,List.cons_append,List.cons_append] at q
  have y := reduce s f f f t
  have eq1 : copies f s.m = f :: (copies f (s.m-3) ++ [f,f]) := by
    rw [once _ (by omega),show s.m-1 = s.m-3+2 by omega,SingleList.split]
    rfl
  rw [add,eq1,List.cons_append,List.cons_append,List.append_assoc,List.append_assoc,
    List.cons_append] at y
  let r := f :: iter f f s.J :: (copies f s.R ++ t)
  have t1 := s.two
  have m : r.length = B s := by
    simp only [r,t,List.length_cons,List.length_append,SingleList.size,B,M]
    omega
  have u : Last r f := keepOne _ (keepOne _ (keep _ (keep _ (keepOne _
    (SingleSpot.many _ (by omega))))))
  exact q.trans (y.trans ((collapse a e (f :: r)).trans (aux a r m u)))

end FrontierResearch.SingleSeveral
