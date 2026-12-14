import FrontierResearch.SingleHitSpecial

/-! In the middle word an ordinary multiplier need only avoid the bare payload. At U, the first LLD creates the special partial call when its input reaches the payload. -/
namespace FrontierResearch.SingleHitOrdinary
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

theorem ordinary (h : Safe c a) (e : ¬Path c a F) (g : Safe c z) (u : Avoids c a)
    (w : Word) : Safe c (form a z w) := by
  induction w with
  | start => exact .ap h g (fun _ => u)
  | L _ ih => exact .ap h ih (fun _ => u)
  | D _ ih => exact SingleHitValid.apply ih h e

theorem onLeft (h : Safe c a) (g : Path c a X) (m : Safe c p ∧ ¬Path c p F) :
    Safe c (a ⋄ p) ∧ ¬Path c (a ⋄ p) F := by
  refine ⟨SingleHitValid.apply h m.1 m.2,fun e => ?_⟩
  cases converge (ap g p) rfl e with | more f _ => cases f

theorem atX (h : Safe c a) (g : Path c a X) (z : Raw) (r : Starts w) :
    Safe c (form a z w) ∧ ¬ Path c (form a z w) F := by
  have d (t : Word) := SingleSolitary.bigger g z t
  induction r with
  | base => exact ⟨fromValid (d _).1,(d _).2⟩
  | left _ ih => exact onLeft h g ih
  | pair => exact ⟨fromValid (d _).1,(d _).2⟩

theorem partial1 (h : Safe c a) (g : Path c a .u) (m : Safe c p ∧ ¬Path c p F) :
    Safe c (a ⋄ p) ∧ ¬Path c (a ⋄ p) F :=
  ⟨SingleHitValid.apply h m.1 m.2,notF (ap g _) .u1⟩

theorem atU (h : Safe c a) (g : Path c a .u) (i : Safe c z) (r : Starts w) :
    ¬¬(Safe c (form a z w) ∧ ¬ Path c (form a z w) F) := by
  induction r with
  | base =>
    intro no
    have m := lift g [a ⋄ z,a]
    have e : ¬Path c z F := fun u => no ⟨prior m (.special g u),notF m .u2⟩
    exact no ⟨SingleHitValid.apply (partial1 h g (partial1 h g ⟨i,e⟩)).1 h (notF g .u),
      notF m .u2⟩
  | left _ ih => exact fun no => ih (fun v => no (partial1 h g v))
  | @pair w _ ih =>
    intro no
    apply ih
    intro v
    exact no ⟨SingleHitValid.apply (partial1 h g v).1 h (notF g .u),
      notF (lift g [form a z w,a]) .u2⟩

theorem middle (h : Safe c a) (e : ¬Path c a F) (i : Safe c z) (r : Starts w) :
    ¬¬ Safe c (form a z w) := by
  intro no
  exact no (ordinary h e i ⟨fun g => no (atX h g z r).1,
    fun g => atU h g i r (fun v => no v.1)⟩ _)

end FrontierResearch.SingleHitOrdinary
