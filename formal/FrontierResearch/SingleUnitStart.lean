import FrontierResearch.SingleUnitApply

/-! Feed the short state to the receiver. The whole list of controls is independent of the input. -/
namespace FrontierResearch.SingleUnitStart
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good)
open SingleBlankBase (eval)
open SingleSeries (old_pad)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitFlow (Flow Valid join change stage padding)
open SingleUnitFrame (Frame A Q)
variable {b : Frame s}
open SingleUnitTable (recvr)
open SingleUnitLayout (Layout Y H oldH)
variable {d : Layout b}
open SingleUnitApply (Control)
open SingleUnitFlow (only same valid)
open SingleUnitApply (child clean two pair)
open SingleSoleLast (width choose)

def Initial (d : Layout b) (x : T 1) := U s ⬝ Y d x

def Can (d : Layout b) (A : T 1 → T 1) :=
  ∃ l, Valid (Control d) l ∧ Flow s A l

theorem chain {A G : T 1 → T 1} (u : Can d A) (v : Can d G) :
    Can d (fun x => G (A x)) := by
  obtain ⟨l,h,f⟩ := u
  obtain ⟨t,r,g⟩ := v
  exact ⟨_,valid r h,join f g⟩

theorem feed (o : Good s p) (d : Layout b) :
    Can d (fun x => spell (H d p) (pad (Q b-2) (eval s x b.c.d.v)) s.w) :=
  ⟨_,valid (only (.inr (.inr ⟨p,rfl⟩))) (valid (same (.inl rfl) _)
    (valid (only (.inr (.inl rfl))) (same (.inl rfl) _))),
   join (join (clean b.c) (padding b.c _)) (stage b.c (oldH d o))⟩

theorem applyAt (d : Layout b) (o : Good s f) : Can d (fun x => f ⬝ x) := by
  rcases b.c.d.ending with ⟨w,e⟩|⟨w,e⟩
  · obtain ⟨l,h,u⟩ := feed (old_pad 2 o) d
    refine ⟨l,h,change u (fun x => ?_)⟩
    have m := two d (pad 2 f) f e rfl (eval s x b.c.d.v)
    rw [SingleUnitBase.endL b.c e] at m ⊢
    exact m.trans (choose b.c.d .seed x f _)
  obtain ⟨l,h,u⟩ := feed (old_pad (width s b.c.d.v) o) d
  refine ⟨l,h,change u (fun x => ?_)⟩
  have m := choose b.c.d b.c.d.v x f (H d (pad (width s b.c.d.v) f))
  rw [child b.c x] at m
  exact (pair d _ e _).trans m

theorem program (d : Layout b) :
    ∃ p l, Good s p ∧ Valid (Control d) l ∧
      ∀ x, Conv (p ⬝ x) (app (recvr s ⬝ Initial d x) l) := by
  have f := chain (chain (applyAt d (old_u _)) (applyAt d (old_ap (old_u _) d.oldL)))
    (applyAt d (old_u _))
  obtain ⟨l,h,u⟩ := f
  obtain ⟨p,o,r⟩ := u (SingleUnitTable.oldR _)
  exact ⟨p,l,o,h,r⟩

end FrontierResearch.SingleUnitStart
