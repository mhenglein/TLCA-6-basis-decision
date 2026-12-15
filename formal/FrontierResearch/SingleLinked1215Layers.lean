import FrontierResearch.SingleLinked1215Cancel

/-! A chain of actions U c U over K, allowing head preparation. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleArity renaming trans → chase

/-- One or more layers. The function below the last layer acts
as K on all arguments. Each new action is specified by head steps. -/
inductive Layers : Raw → Prop
  | base {p c : Raw} : Acts c .k →
      (∀ a, Path rule (p ⋄ a) (.u ⋄ (c ⋄ a) ⋄ R a)) → Layers p
  | add {p c : Raw} : Layers c →
      (∀ a, Path rule (p ⋄ a) (.u ⋄ (c ⋄ a) ⋄ R a)) → Layers p

theorem layersBefore (f : Acts p q) (h : Layers q) : Layers p := by
  cases h with
  | base k g => exact .base k (fun a => chase (f a) (g a))
  | add k g => exact .add k (fun a => chase (f a) (g a))

theorem layersReturn (h : Layers p) (test : Acts (R x) .k) (w : Raw) :
    Path rule (p ⋄ x ⋄ w) x := by
  have next {p c : Raw} (f : ∀ a, Path rule (p ⋄ a) (.u ⋄ (c ⋄ a) ⋄ R a))
      (ih : Path rule (c ⋄ x ⋄ w) x) : Path rule (p ⋄ x ⋄ w) x := by
    have start := chase (SingleSuffix.left (f x) w) (.more fire .done)
    have top := SingleSuffix.left (test (c ⋄ x ⋄ w)) (R w)
    apply chase start
    apply chase top
    apply Path.more Step.k
    exact ih
  induction h with
  | base k f => exact next f (chase (SingleSuffix.left (k x) _) (.more .k .done))
  | add _ f ih => exact next f ih

theorem pathsKK (v : Shrink rule p q) (h : Path rule p (.k ⋄ .k)) :
    Path rule q (.k ⋄ .k) := by
  generalize eq : Raw.k ⋄ Raw.k = z at h
  induction h generalizing q with
  | done =>
    subst_vars
    cases v with
    | step d => exact (stuckK d).elim
    | pair f g =>
      cases f with
      | step d => cases d
      | k => cases g with
        | step d => cases d
        | k => exact .done
  | more d _ ih =>
    rcases sync d v with a|⟨_,s,a⟩
    · exact ih a eq
    exact .more s (ih a eq)

theorem incompatibleHeads (h : Path rule p (.k ⋄ .k))
    (v : Path rule p (.u ⋄ x ⋄ y)) : False := by
  generalize eq : Raw.k ⋄ Raw.k = z at h
  induction h with
  | done =>
    subst_vars
    cases v with | more d => exact stuckK d
  | more d _ ih =>
    cases v with
    | done => exact stuckU d
    | more s w =>
      cases SingleSuffix.unique d s
      exact ih w eq

theorem noLayersAfter (v : Shrink rule p q) (f : Acts p .k) (h : Layers q) : False := by
  cases h with
  | base _ g | add _ g => exact incompatibleHeads (pathsKK (.pair v .k) (f .k)) (g .k)

end FrontierResearch.SingleLinked1215
