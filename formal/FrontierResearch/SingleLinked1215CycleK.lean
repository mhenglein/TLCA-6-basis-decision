import FrontierResearch.SingleLinked1215ForcedLayers

/-! The three phases of the K cycle under the triple operation. Only the
zero phase can pass an argument. Path expansion is used on K actions. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleArity renaming trans → chase

theorem formDead (h : KForm p) : ¬ Live rule p := by
  induction h with
  | k => exact noK
  | step d _ ih => exact no_move d ih
  | pair _ _ f g => exact no_ap (no_ap noU f) g

theorem formPath (u : Path rule p q) (h : KForm q) : KForm p := by
  induction u with
  | done => exact h
  | more d _ ih => exact .step d (ih h)

theorem shrinkK (h : Shrink rule p q) (g : KForm q) : KForm p := by
  induction g generalizing p with
  | k => exact formPath (toK h) .k
  | step s _ ih =>
    obtain ⟨_,f,w⟩ := expandStep s h
    exact formPath f (ih w)
  | pair _ _ l r =>
    obtain ⟨_,_,f,g,b⟩ := separate h
    obtain ⟨_,_,d,root,a⟩ := separate g
    exact formPath (chase f (SingleSuffix.left
      (chase d (SingleSuffix.left (toU root) _)) _)) (.pair (l a) (r b))

theorem strictTop (h : Pattern x z N) : KForm (R (Q (.u ⋄ x ⋄ z))) :=
  shrinkK (prepareR (pack h.returned)) h.strictK

inductive Kite (p : Raw) : Prop
  | zero : KForm p → Kite p
  | one {a : Raw} : Path rule p (.k ⋄ a) → KForm a → Kite p
  | two {a b : Raw} : Path rule p (.k ⋄ a) → Path rule a (.k ⋄ b) → KForm b → Kite p

theorem kiteR (h : Kite w) : Kite (R w) := by
  cases h with
  | zero g => exact .two (formActs g _) (formActs g _) g
  | one d g => exact .zero (formPath (chase (SingleSuffix.left d _) (.more .k .done)) g)
  | two d u g => exact .one (chase (SingleSuffix.left d _) (.more .k u)) g

theorem kitePass (h : Kite w) (u : Pass rule w t e s i) : KForm w := by
  cases h with
  | zero g => exact g
  | one d _ | two d _ _ => exact (excludes ⟨_,d⟩ u).elim

theorem threeK (h : KForm p) : KForm (R (R (R p))) :=
  formPath (chase (SingleSuffix.left
    (chase (SingleSuffix.left (formActs h _) _) (.more .k (formActs h _))) _)
    (.more .k .done)) h

theorem skipK (h : KForm b) (a t : Raw) : Path rule (.u ⋄ a ⋄ b ⋄ t) (a ⋄ t) :=
  .more fire (chase (SingleSuffix.left (formActs h _) _) (.more .k .done))

end FrontierResearch.SingleLinked1215
