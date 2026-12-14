import FrontierResearch.SingleBlankMark

/-! Transport the initial LLD test inward. Its only use is a B immediately outside the seed, at two trailing copies and terminal L with no DD. -/
namespace FrontierResearch.SingleBlankReach
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleOneLoad (C)
open SingleOneTail (Route base)
open SingleSeries (list old_pad)
open SingleMany (first more operands carry)
open SingleBalance (Balanced)
open SingleHot (HasD)
open SingleTail (shift)

open SingleBlankBase (Layers Scope Data B eval rank encode count noLead low)
variable {s : Spec} {v : Layers} {w : Word} {a p x y z u : T n}

open SingleBlankTrigger (Acts cost fire basic trigger single range scale)

open SingleBlankLayer (acts inc width)

open SingleBlankChoice (selectAt forward fixed gain leading seed tip oldForward oldAt)

open SingleBlankPeel (phase small arg oldArg)
open SingleWordChain (Known All Delay)
open SinglePump (Deep)

open SingleOnePass (take)
open SingleBlankDepth (delay)

open SingleBlankSelect (Select High)

open SingleHitGrammar (Starts test)
open SingleBlankSelect (one wide two)

def Safe (s : Spec) := R s=2 → test s.w=false

theorem any (c : Scope s) (h : v=.seed ∨ High s v) : ∃ i, Select s v i := by
  rcases h with rfl|h
  · exact ⟨_,SingleBlankSelect.base c⟩
  obtain ⟨_,_,t⟩ := h 0
  exact ⟨_,t⟩

theorem build (d : Data s) (u : All s) (v : Layers)
    (safe : R s=2 → (∃ z, s.w=.L z) → d.a=none → ¬Starts (encode none v)) :
    v=.seed ∨ High s v := by
  induction v with
  | seed => exact .inl rfl
  | one v ih =>
    obtain ⟨_,r⟩ := any d.toScope (ih fun h z a p => safe h z a (.left p))
    exact .inr (one d u r)
  | both v ih =>
    right
    have k := ih fun h z a p => safe h z a (.pair p)
    by_cases b : 3 ≤ R s
    · obtain ⟨_,r⟩ := any d.toScope k
      exact wide d u r b
    have m : R s=2 := by have := d.r;omega
    rcases k with rfl|k
    · rcases d.ending with ⟨z,e⟩|⟨z,e⟩
      · cases a : d.a with
        | none => exact (safe m ⟨z,e⟩ a .base).elim
        | some w =>
          apply SingleBlankMark.atL d u m e
          rw [d.word,a]
          exact SingleBlankMark.has _ _
      exact SingleBlankDelay.atD d u m e
    exact two d.toScope m k

theorem ready (d : Data s) (u : All s) (h : Safe s) : ∃ i, Select s d.v i := by
  refine any d.toScope (build d u d.v ?_)
  rintro r ⟨z,e⟩ a p
  have b := (SingleHitGrammar.reflect _).mpr p
  have m := d.word
  rw [a] at m
  rw [← m,e,SingleHitGrammar.initial] at b
  have t := h r
  rw [e,test,b] at t
  contradiction

end FrontierResearch.SingleBlankReach
