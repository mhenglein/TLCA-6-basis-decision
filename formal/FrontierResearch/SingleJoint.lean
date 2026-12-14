import FrontierResearch.SingleRead

/-! The two parameters of an affine composition template meet at a fork.
Abstract the second while retaining a single hole for the first. -/
namespace FrontierResearch.SingleJoint
open T SingleWire SingleMarker
open TriadRows (Row)

variable {n : Nat} {c : Row} {a b : T (n+1)}
  {e h l r : T (n+1) → T (n+1)} {f : T (n+1) → T (n+1) → T (n+1)}

inductive Joint (c : Row) : (T (n+1) → T (n+1) → T (n+1)) → Prop
  | lr {e l r : T (n+1) → T (n+1)} : Context c e → Context c l → Context c r →
      Joint c (fun x y => e (l x ⬝ r y))
  | rl {e l r : T (n+1) → T (n+1)} : Context c e → Context c l → Context c r →
      Joint c (fun x y => e (l y ⬝ r x))

theorem around (t : Context c e) (j : Joint c f) :
    Joint c (fun x y => e (f x y)) := by
  cases j with
  | lr q v w => exact .lr (nest t q) v w
  | rl q v w => exact .rl (nest t q) v w

theorem first (j : Joint c f) (t : Old c b) : Context c (fun x => f x b) := by
  cases j with
  | lr q v w => exact nest q (.right (plug w t) v)
  | rl q v w => exact nest q (.left (plug v t) w)

theorem second (j : Joint c f) (t : Old c a) : Context c (fun y => f a y) := by
  cases j with
  | lr q v w => exact nest q (.left (plug v t) w)
  | rl q v w => exact nest q (.right (plug w t) v)

theorem hide (w : Tools c n) (j : Joint c w.compose)
    (u : Context c e) (v : Context c l) (s : Context c r) :
    ∃ q, Context c q ∧ ∀ x y, Conv (q x ⬝ y) (e (l x ⬝ r y)) := by
  obtain ⟨E,hE,eq⟩ := abstract_one w u
  obtain ⟨R,hR,rq⟩ := abstract_one w s
  refine ⟨_,nest (second j hE) (nest (first j hR) v),fun x y => ?_⟩
  exact (w.after _ _ _).trans ((Conv.ap (.refl _)
    ((w.after _ _ _).trans (.ap (.refl _) (rq y)))).trans (eq _))

theorem hide_flip (w : Tools c n) (t : Context c w.flip) (j : Joint c w.compose)
    (u : Context c e) (v : Context c l) (s : Context c r) :
    ∃ q, Context c q ∧ ∀ x y, Conv (q x ⬝ y) (e (l y ⬝ r x)) := by
  obtain ⟨E,hE,eq⟩ := abstract_one w u
  obtain ⟨L,hL,lq⟩ := abstract_one w v
  refine ⟨_,nest (second j hE) (nest (first j hL) (nest t s)),fun x y => ?_⟩
  exact (w.after _ _ _).trans ((Conv.ap (.refl _)
    ((w.after _ _ _).trans ((w.exchange _ _).trans (.ap (lq y) (.refl _))))).trans (eq _))

theorem kit (w : Tools c n) (t : Context c w.flip) (j : Joint c w.compose) :
    Nonempty (Kit c n) := by
  have f : ∃ q, Context c q ∧ ∀ x y, Conv (q x ⬝ y) (w.compose x y) := by
    generalize e : w.compose = h
    have m : Joint c h := e ▸ j
    cases m with
    | lr q v r => exact hide w j q v r
    | rl q v r => exact hide_flip w t j q v r
  obtain ⟨q,hq,e⟩ := f
  obtain ⟨b,hb,kb⟩ := abstract_one w hq
  obtain ⟨v,hv,kv⟩ := abstract_one w t
  refine ⟨⟨w,b,v,hb,hv,fun a d x => ?_,fun a x => ?_⟩⟩
  · exact (Conv.ap ((Conv.ap (kb a) (.refl d)).trans (e a d)) (.refl x)).trans (w.after _ _ _)
  · exact (Conv.ap (kv a) (.refl x)).trans (w.exchange _ _)

end FrontierResearch.SingleJoint
