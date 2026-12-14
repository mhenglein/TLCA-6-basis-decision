import FrontierResearch.SingleDualFlow

/-! With the same first entry in every auxiliary appender we can apply any closed K,U term to the input. The full control list remains to be processed. -/
namespace FrontierResearch.SingleDualOperations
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

open SingleDualFlow (Flow padding writePair writeLast)
open SingleOneTail (Route term base)
open SingleDualFlow (one join replace)

theorem route (h : Tail a0 w) : Route a0 w := by
  induction h with
  | start => exact .start
  | resume => exact .resume
  | both _ ih => exact .both ih

theorem peel (d : Case s) (h : lastD s.w=true) (o : Good s p) (v : Tail a0 w)
    (F : T 1 → T 1) (f : Flow s p (fun x => term s w (F x))) :
    Flow s p (fun x => U s ⬝ base s a0 (F x)) := by
  induction v with
  | start | resume => exact f
  | @both a w g ih =>
    obtain ⟨i,r⟩ := SingleOneLayer.holds d.v.one (route g)
    let b := i+R s+s.r
    apply ih
    apply replace (join f (writePair d h o (old_pad b (old_k _))))
    intro x
    obtain ⟨z,k,u⟩ := SingleOneLayer.endB d.v.one r (F x) (pad b k)
    exact (Conv.ap (u.trans (.ap (SingleTail.finish k) (.refl _))) (.refl _)).trans (k_two _ _)

theorem root {G : T 1 → T 1} (v : Tail a0 (.L w))
    (f : Flow s p (fun x => term s (.L w) (G x))) :
    Flow s p (fun x => U s ⬝ base s a0 (G x)) := by
  cases v with | resume => exact f

theorem firstAt (d : Case s) (o : Good s p) : Flow s p (fun x => U s ⬝ x) := by
  have f : Flow s p (fun x => term s s.w (pad d.v.t x)) := by
    intro b v
    exact join (padding d p d.v.t) (one d (old_u _) (.inr (.inl rfl))) v
  have u : Flow s p (fun x => U s ⬝ base s d.v.a (pad d.v.t x)) := by
    cases e : lastD s.w with
    | true => exact peel d e o d.shape _ f
    | false =>
      obtain ⟨w,g⟩ := endsL d e
      have q := d.shape
      rw [g] at q f
      intro b o'
      exact root q f o'
  apply replace u
  exact fun x => .ap (.refl _) (SingleTail.finish (d.v.adds (pad d.v.t x)))

theorem applyAt (d : Case s) (o : Good s p) (v : Good s a) :
    Flow s p (fun x => a ⬝ x) := by
  have m := M2 d
  cases e : lastD s.w with
  | true =>
    apply replace (join (firstAt d o) (writePair d e o (old_pad 2 v)))
    intro x
    have t := select s x a (H s p (pad 2 a))
    rw [m] at t
    exact t
  | false =>
    apply replace (join (join (firstAt d o) (writeLast d e o (old_pad 2 v)))
      (writeLast d e o (old_k _)))
    intro x
    have t := select s x a k
    rw [m] at t
    exact t

end FrontierResearch.SingleDualOperations
