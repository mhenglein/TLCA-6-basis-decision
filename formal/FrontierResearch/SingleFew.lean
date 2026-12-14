import FrontierResearch.SingleSecondList

/-! Evaluate the K and U calls with one or two leading copies. -/
namespace FrontierResearch.SingleFew
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck SingleLayout SingleDesign
open SingleAdjacent (Reset)
open SingleBackSlots (coeff)
open SingleLaunch (tt)

variable {s : Spec} {z f : T 1}

theorem oneK (a : Writes f (dataList s z)) (e : s.m = 1) (v : T 1) :
    Reset (op s ⬝ f) k v := by
  have q := SingleGrid.step s.toCounts s.m f k v
  rw [show copies f s.m = [f] by rw [e]; rfl] at q
  have i := tt a
  rw [out,if_pos e] at i
  have r := s.two
  refine q.trans ((lift (k_two f (iter f v s.J)) _).trans ?_)
  rw [SingleGrid.first,app]
  exact (lift i _).trans (leave (n := s.R-2) (p := op s) (SingleSpot.many f (by omega))
    (by rw [SingleList.size];omega))

theorem oneU (a : Writes f (dataList s z)) (e : s.m = 1) (v : T 1) :
    Conv (op s ⬝ f ⬝ op s ⬝ v) (app v (SingleSecondList.one s f z)) := by
  have q := SingleGrid.step s.toCounts s.m f (op s) v
  rw [show copies f s.m = [f] by rw [e]; rfl,SingleGrid.first] at q
  have g := reduce s f (iter f v s.J) f (copies f (s.R-1))
  rw [add,e] at g
  have r := s.two
  rw [SingleSecondList.one,show 2*s.R-1 = s.R+(s.R-1) by omega,SingleList.split,append]
  exact q.trans (g.trans (lift (times a _ _) _))

theorem twoK (a : Writes f (dataList s z)) (e : s.m = 2) (v : T 1) :
    Conv (op s ⬝ f ⬝ k ⬝ v) (app v (SingleSecondList.two s f z)) := by
  have q := SingleGrid.step s.toCounts s.m f k v
  rw [show copies f s.m = [f,f] by rw [e]; rfl] at q
  rw [SingleSecondList.two,append]
  exact q.trans ((lift (k_two f f) (iter f v s.J :: copies f s.R)).trans
    (lift (times a (s.J+1) v) _))

theorem twoU (a : Writes f (dataList s z)) (e : s.m = 2) (v : T 1) :
    Reset (op s ⬝ f) (op s) v := by
  have q := SingleGrid.step s.toCounts s.m f (op s) v
  rw [show copies f s.m = [f,f] by rw [e]; rfl] at q
  have g := reduce s f f (iter f v s.J) (copies f s.R)
  rw [add,e] at g
  have i := tt a
  rw [out,if_neg (by omega),if_pos e] at i
  let l := f :: iter f (iter f v s.J) s.J :: (copies f s.R ++ copies f s.R)
  have u : Last l f := keepOne _ (keepOne _ (keep _ (SingleSpot.many _ (by have := s.two; omega))))
  refine q.trans (g.trans ((lift i l).trans ?_))
  exact leave (n := 2*s.R+1) (p := op s) u
    (by unfold l;rw [List.length_cons,List.length_cons,List.length_append,SingleList.size];omega)

end FrontierResearch.SingleFew
