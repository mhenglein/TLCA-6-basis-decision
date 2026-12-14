import FrontierResearch.SingleHitOrdinary

/-! An extra syntactic exclusion at zero leading and two trailing copies. The first trailing copy protects the middle even when it reaches bare F. -/
namespace FrontierResearch.SingleHitDecision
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

open SingleHead (hit_closed transport)
open SingleStation (action)
open LastBlock (basis)

theorem pair (s : Network) (i : Safe s.c t) (j : Safe s.c (a ⋄ y))
    (v : Safe s.c a) (n : ¬ Path s.c a F) : ¬¬ Safe s.c (t ⋄ (a ⋄ y) ⋄ a) := by
  intro no
  apply no
  apply SingleHitValid.apply _ v n
  apply Safe.ap i j
  intro e
  constructor
  · intro u
    exact no (.big ⟨X,_,_,ap (ap u _) _,rfl⟩)
  · intro u
    apply no
    refine .late ⟨1,back (lift u [a ⋄ y,a,X]) ?_⟩
    apply (hit_step (action s _ _ _)).mpr
    obtain ⟨l,g,b,_,_⟩ := SingleStation.first s (a ⋄ y) X
    rw [b,stack]
    have h : Hit s.c (a ⋄ y) := ⟨_,e,rfl⟩
    exact stack_hit (transport (hit_closed _) h (.ap .same (.win (stack_hit h l)))) g

theorem standard (r : Starts w) : Standard (row (.L w)) := by
  intro a b z h e init i no
  apply SingleHitOrdinary.middle h e i (.left r)
  intro j
  rw [SingleHitGrammar.eq] at no
  exact pair (net [] (.L w) [dot]) init (y := form a z w) j h e
    (fun d => no (SingleHitValid.apply d h e))

theorem denied (r : Starts w) :
    ¬ Represents (basis (row (.L w))) SingleReturn.turn ∧
    ¬ SingleOpen.Composition (row (.L w)) := by
  let s := net [] (.L w) [dot]
  have u : Standard s.c := standard r
  have v : Exceptional s.c := SingleHitSpecial.exceptional r
  exact ⟨SingleHitTargets.closed s u v,SingleHitTargets.composition s u v⟩

theorem excluded (h : SingleHitGrammar.test w) :
    ¬Complete (basis (SingleSpelling.row ⟨0,1,w⟩)) := by
  cases w with
  | start | D => contradiction
  | L w => exact fun t => (denied ((SingleHitGrammar.reflect w).mp h)).1 (t _)

end FrontierResearch.SingleHitDecision
