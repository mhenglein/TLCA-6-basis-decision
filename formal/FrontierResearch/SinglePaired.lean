import FrontierResearch.SingleSeveral

/-! Discharge every control obligation for the explicit layout. The short case never asks for a U K reset. -/
namespace FrontierResearch.SinglePaired
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleDesign SingleAdjacent SingleBands
open SingleFew SingleSeveral SingleReply
open LastBlock (basis)

variable {s : Spec} {z f : T 1}

theorem beforeK (a : Writes f (dataList s z)) (e : 2 ≤ s.m) (w : T 1) :
    ∃ l, Reply s f l ∧ Conv (op s ⬝ f ⬝ k ⬝ w) (app w l) := by
  by_cases q : s.m = 2
  · exact ⟨_,SingleSecondList.middle s f z q,twoK a q w⟩
  · have u : 3 ≤ s.m := by omega
    exact ⟨_,SingleSecondList.rest s f z u,manyK a u w⟩

theorem afterU (a : Writes f (dataList s z)) (e : 2 ≤ s.m) (w : T 1) :
    Reset (op s ⬝ f) (op s) w := by
  by_cases q : s.m = 2
  · exact twoU a q w
  · exact manyU a (by omega) w

theorem ready (s : Spec) : SingleHarness.Ready s (main s) (list s) := by
  intro z f v
  have a : Writes f (dataList s z) := v
  refine ⟨SingleLaunch.init a,fun q e _ => SingleLaunch.phase a q e,
    ?_,?_,?_,?_,afterU a⟩
  · by_cases h : s.m = 1
    · exact oneK a h _
    · obtain ⟨l,b,g⟩ := beforeK a (by have := s.pos;omega) k
      exact g.trans (answerK b (fun e => h e.1))
  · by_cases h : s.m = 1
    · exact oneK a h _
    · obtain ⟨l,b,g⟩ := beforeK a (by have := s.pos;omega) (op s)
      exact g.trans (answerU b)
  · by_cases h : s.m = 1
    · exact (oneU a h _).trans (answerU (SingleSecondList.first _ _ _ h))
    · exact afterU a (by have := s.pos;omega) _
  · intro q
    by_cases h : s.m = 1
    · exact (oneU a h _).trans (answerK (SingleSecondList.first _ _ _ h) q)
    · exact afterU a (by have := s.pos;omega) _

theorem complete (s : Spec) : Complete (basis (row s.toCounts s.m)) :=
  SingleHarness.complete s (oldMain s) (wMain s) (ready s)

end FrontierResearch.SinglePaired
