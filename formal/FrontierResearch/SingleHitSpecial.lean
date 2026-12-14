import FrontierResearch.SingleHitPrefix

/-! An exceptional partial call reaches a long list of hits and one final partial term. The same length controls the restart on every possible next input. -/
namespace FrontierResearch.SingleHitSpecial
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleHead (Hit Later hit_ap hit_step later_ap later_step no_hit)
open SingleValid (Large Avoids noF notF onX converge stable noLater falseBig)
open SingleYield (ap lift)
open SinglePairing (stack_hit back)
open SingleStation (Network)
open SingleWord (Word rule form net)
open SingleShape (dot)
open SingleArity (trans)

open SingleHitReplay (again)

open SingleHitValid (Safe Standard Exceptional fromValid prior)

open SingleHitGrammar (Starts row fire hit)

open SingleHitEmit (Out join)

open SingleHitPrefix (noBad)

theorem returns (h : Path (row (.L w)) a .u) (e : Path (row (.L w)) v F) (r : Starts w)
    (y z : Raw) :
    Out (row (.L w)) y (run v (form (a ⋄ v) y (.L w)) z (row (.L w)))
      (SingleHitEmit.count (.L w)+2) := by
  have u : Hit (row (.L w)) v := ⟨_,e,rfl⟩
  rw [SingleHitGrammar.eq]
  exact SingleHitEmit.tail (SingleHitEmit.all h e r y _) (push u (push u (nil _)))

theorem finish (h : Path (row (.L w)) a .u) (e : Path (row (.L w)) v F) (r : Starts w)
    (i : Safe (row (.L w)) y) (x : Raw) :
    ¬¬ Safe (row (.L w)) (form (a ⋄ v) y (.L w) ⋄ x ⋄
      form v (form (a ⋄ v) y (.L w)) (.L w) ⋄ v ⋄ v ⋄ form (a ⋄ v) y (.L w)) := by
  let Q := form (a ⋄ v) y (.L w)
  let P := form v Q (.L w)
  obtain ⟨t,b,g,u⟩ := SingleHitEmit.all h e r y x
  let l := t++[P,v]
  have n : l.length=SingleHitEmit.count (.L w)+2 := by rw [List.length_append,b];rfl
  have m : Hit (row (.L w)) v := ⟨_,e,rfl⟩
  have p : Every (Hit (row (.L w))) l := join g (push (hit e _ _) (push m (nil _)))
  intro no
  have avoid : ¬Safe (row (.L w)) (stack y l ⋄ v ⋄ Q) := by
    intro j
    unfold l at j
    rw [stack_append] at j
    exact no (prior (lift u [P,v,v,Q]) j)
  have rest : ∀ z, Out (row (.L w)) y (run v Q z (row (.L w))) l.length := by
    rw [n];exact returns h e r y
  have f := noBad p m rest avoid
  have q : Path (row (.L w)) Q (.u ⋄ v ⋄ form (a ⋄ v) y w) := lift h [v,form (a ⋄ v) y w]
  have valid : Safe (row (.L w)) Q := by
    apply prior q
    apply Safe.all
    intro z
    obtain ⟨b,j,g',t'⟩ := SingleHitEmit.emit h e r y z
    exact prior t' (SingleHitPrefix.extend i f g' (by omega))
  have ready := SingleHitPrefix.extend i f p (Nat.le_succ _)
  have d := Safe.ap ready (.late ⟨0,m⟩) (fun _ => f l p (Nat.le_refl _))
  exact avoid (SingleHitValid.apply d valid (notF q .u2))

theorem exceptional (r : Starts w) : Exceptional (row (.L w)) := by
  intro a v y h e i no
  let B := a ⋄ v
  let Q := form B y (.L w)
  let z := form Q B w
  have p : Path (row (.L w)) (run B a y (row (.L w))) (B ⋄ (Q ⋄ z) ⋄ Q ⋄ Q) := by
    rw [SingleHitGrammar.eq]
    exact SingleArity.trans (lift h [Q,B,B]) (.more (fire _ _ _ _) .done)
  have j := SingleArity.trans p (ap (SingleHitEmit.fireB h v (Q ⋄ z) Q) Q)
  exact finish h e r i z (fun g => no (prior j g))

end FrontierResearch.SingleHitSpecial
