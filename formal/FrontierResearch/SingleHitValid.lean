import FrontierResearch.SingleHitReplay

/-! Validity extended by backward steps and two kinds of partial U. Forward preservation requires separate checks for ordinary and special U calls. -/
namespace FrontierResearch.SingleHitValid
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

inductive Safe (c : Row) : Raw → Prop
  | name : Safe c (.name i)
  | k : Safe c .k
  | u : Safe c .u
  | late : Later c p → Safe c p
  | big : Large c p → Safe c p
  | ap : Safe c p → Safe c q → (Path c q F → Avoids c p) → Safe c (p ⋄ q)
  | prior : Step c p q → Safe c q → Safe c p
  | all : (∀ z, Safe c (run a p z c)) → Safe c (.u ⋄ a ⋄ p)
  | special : Path c a .u → Path c v F → Safe c (.u ⋄ (a ⋄ v) ⋄ a)

theorem fromValid (h : SingleValid.Valid c p) : Safe c p := by
  induction h with
  | name => exact .name
  | k => exact .k
  | u => exact .u
  | late v => exact .late v
  | big v => exact .big v
  | ap _ _ t a b => exact .ap a b t

theorem prior (h : Path c p q) (v : Safe c q) : Safe c p := by
  induction h with
  | done => exact v
  | more m _ ih => exact .prior m (ih v)

theorem apply (h : Safe c p) (v : Safe c q) (n : ¬ Path c q F) : Safe c (p ⋄ q) :=
  .ap h v (fun e => (n e).elim)

theorem first (s : Network) (v : Safe s.c (.u ⋄ a)) : Safe s.c a ∧ ¬ Path s.c a F := by
  cases v with
  | late h => exact (noLater s _ h).elim
  | big h => exact (falseBig .u1 h).elim
  | ap _ t g => exact ⟨t,fun v => (g v).2 .done⟩
  | prior m _ => cases m with | left e => cases e

theorem select (h : Safe c (.k ⋄ p)) (q : Raw) : Safe c p := by
  cases h with
  | big v => exact (falseBig .k1 v).elim
  | late v => exact .late ((later_step .k).mp (later_ap v q))
  | ap _ t _ => exact t
  | prior m _ => cases m with | left e => cases e

theorem invert (h : Safe c (X ⋄ p)) : Safe c p ∧ ¬ Path c p F := by
  cases h with
  | late v => exact (SingleHead.no_later (p := X ⋄ p) rfl v).elim
  | big v =>
    obtain ⟨_,_,_,e,_⟩ := v
    cases e with | more m _ => cases m with | left j => cases j
  | ap _ v f => exact ⟨v,fun e => (f e).1 .done⟩
  | prior m _ => cases m with | left e => cases e

def Standard (c : Row) := ∀ {a b z}, Safe c a → (¬ Path c a F) →
    Safe c b → Safe c z → ¬¬ Safe c (run a b z c)

def Exceptional (c : Row) := ∀ {a v z}, Path c a .u → Path c v F →
    Safe c z → ¬¬ Safe c (run (a ⋄ v) a z c)

theorem keep (s : Network) (ok : Standard s.c) (extra : Exceptional s.c)
    (m : Step s.c p q) (v : Safe s.c p) : ¬¬ Safe s.c q := by
  intro no
  induction m with
  | left m ih =>
    cases v with
    | late g => exact no (.late ((later_step (.left m)).mp g))
    | big g => exact no (.big (stable (.left m) g))
    | ap v w b =>
      apply ih v
      intro d
      exact no (.ap d w (fun u => ⟨fun h => (b u).1 (.more m h),fun h => (b u).2 (.more m h)⟩))
    | prior e t => cases SingleSuffix.unique e (.left m);exact no t
    | all | special => cases m with | left j => cases j
  | @k p q =>
    cases v with
    | late g => exact no (.late ((later_step .k).mp g))
    | big g => exact no (.big (stable .k g))
    | ap t _ _ => exact no (select t q)
    | prior e t => cases SingleSuffix.unique e .k;exact no t
  | @u a b z =>
    cases v with
    | late g => exact no (.late ((later_step .u).mp g))
    | big g => exact no (.big (stable .u g))
    | prior e t => cases SingleSuffix.unique e .u;exact no t
    | ap t hz _ =>
      cases t with
      | late g => exact no (.late ((later_step .u).mp (later_ap g z)))
      | big g => exact (falseBig .u2 g).elim
      | ap p q _ => exact ok (first s p).1 (first s p).2 q hz no
      | prior e _ => cases e with | left i => cases i with | left j => cases j
      | all h => exact no (h _)
      | special p q => exact extra p q hz no

end FrontierResearch.SingleHitValid
