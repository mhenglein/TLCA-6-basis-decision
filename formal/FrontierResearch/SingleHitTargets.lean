import FrontierResearch.SingleHitValid

/-! The two readbacks of SingleValid also follow from the enlarged invariant. Only the terminal unary X form is inverted. -/
namespace FrontierResearch.SingleHitTargets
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

open SingleHitValid (Safe Standard Exceptional fromValid invert keep)
open SingleValid (valid pure raw older)
open SingleReturn (turn)
open LastBlock (basis)
open T

theorem closed (s : Network) (ok : Standard s.c) (extra : Exceptional s.c) : ¬ Represents (basis s.c) turn := by
  rintro ⟨u,b,e⟩
  let t := var (n := 2) none ⬝ var (some none)
  obtain ⟨p,hp,r⟩ := SingleStore.pure_tree b
  have d := Cancel.conv_substitute e (n := 2) Empty.elim
  rw [← r] at d
  let f := interp s.c F
  let x := interp s.c X
  have a : Conv (interp s.c (p ⋄ F ⋄ X)) (x ⬝ f) :=
    (Conv.ap (Conv.ap d (.refl f)) (.refl x)).trans
      ((Conv.ap (Conv.beta (lam t) f Empty.elim) (.refl x)).trans
        (Conv.beta t x (cons f Empty.elim)))
  obtain ⟨q,m,v⟩ := unary a
  have h : Avoids s.c p := by
    constructor
    · exact fun k => preserve step_old k (SingleVisible.plain hp) rfl
    intro k
    have g := converge m rfl (lift k [F,X])
    change Path _ (.u ⋄ F ⋄ X) _ at g
    cases g with | more e _ => cases e with | left j => cases j with | left l => cases l
  have j := Safe.ap (fromValid (valid (pure hp))) .name (fun _ => h) (q := F)
  exact SingleSuffix.persist (keep s ok extra) m (SingleHitValid.apply j .name (onX .done)) (fun w => (invert w).2 (bare v))

theorem composition (s : Network) (ok : Standard s.c) (extra : Exceptional s.c) : ¬ SingleOpen.Composition s.c := by
  rintro ⟨_,b,e⟩
  obtain ⟨p,h,r⟩ := raw b
  let f := interp s.c F
  let x := interp s.c X
  have d := Cancel.conv_substitute e (cons f (older s.c))
  rw [SingleOpen.instantiate,← r] at d
  change Conv (interp s.c (p ⋄ F)) (x ⬝ (x ⬝ f)) at d
  obtain ⟨q,m,v⟩ := unary d
  obtain ⟨t,n,u⟩ := unary v
  have j : Avoids s.c p := by
    constructor
    · intro k
      have g := converge m rfl (lift k [F])
      change Path _ (X ⋄ F) _ at g
      cases g with
      | done => cases n with | more a _ => cases a
      | more a _ => cases a with | left l => cases l
    intro k
    have g := converge m rfl (lift k [F])
    change Path _ (.u ⋄ F) _ at g
    cases g with | more a _ => cases a with | left l => cases l
  apply SingleSuffix.persist (keep s ok extra) m (.ap (fromValid (valid h)) .name (fun _ => j))
  intro w
  exact SingleSuffix.persist (keep s ok extra) n (invert w).1 (fun a => (invert a).2 (bare u))

end FrontierResearch.SingleHitTargets
