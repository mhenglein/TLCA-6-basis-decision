import FrontierResearch.SingleBlankLayer

/-! Selectors for peeling an A or B layer. The first A offers two ways to return the input, consuming either two or three places. -/
namespace FrontierResearch.SingleBlankChoice
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleOneLoad (C)
open SingleOneTail (Route base)
open SingleSeries (list old_pad)
open SingleMany (first more operands carry)
open SingleBalance (Balanced)
open SingleHot (HasD)
open SingleTail (shift)

open SingleBlankBase (Layers Scope Data B eval rank encode count noLead low)
variable {s : Spec} {v : Layers} {w : Word} {a p x y z u : T n}

open SingleBlankTrigger (Acts cost fire basic trigger single range scale)

open SingleBlankLayer (acts inc width)

def fixed (s : Spec) (p : T n) := pad (rank s) p
def forward (s : Spec) (p : T n) := U s ⬝ fixed s p

theorem leading (c : Scope s) (w : Word) (p x z : T n) :
    Added (x ⬝ p) (cost w (R s)) (spell (forward s p) x w ⬝ z) := by
  induction w generalizing z with
  | start =>
    rw [cost,lefts,rights,Nat.one_mul]
    exact shift (.ap (.refl _) (SingleBlankTrigger.padded c p z))
      (before (operands _ _ _) (fire c _ _ _))
  | L w ih =>
    have g := fire c (fixed s p) (spell (forward s p) x w) z
    rw [cost,lefts,rights,Nat.succ_mul,Nat.add_right_comm]
    exact before (more (ih _) _ _) g
  | D w ih => exact .push (ih _) (.refl _)

theorem head (c : Scope s) (p x z : T n) :
    Added (x ⬝ p) (R s) (forward s p ⬝ x ⬝ z) :=
  shift (.ap (.refl _) (SingleBlankTrigger.padded c p z))
    (before (operands _ _ _) (fire c _ _ _))

theorem seed (c : Scope s) (p x z : T n) :
    Conv (U s ⬝ x ⬝ pad s.r p ⬝ z) (p ⬝ x ⬝ x) := by
  have j := c.r
  unfold R at j
  have e := fire c x (pad s.r p) z
  rw [R] at e
  rw [show s.r=s.r-1+1 by omega] at e ⊢
  exact e.trans (.ap (.ap ((carry (k_two _ _) _ _).trans
    (SingleSeries.drop _ _ _)) (.refl _)) (.refl _))

theorem tip (c : Scope s) (p x z : T n) :
    Conv (U s ⬝ x ⬝ pad (R s) p ⬝ z) (p ⬝ x) := by
  rw [← noLead c]
  exact select s _ _ _

def selectAt (s : Spec) (p : T n) : Layers → T n
  | .seed => p
  | .one v => pad (R s) (forward s (selectAt s p v))
  | .both v =>
    if R s=2 then pad (cost s.w (inc s v)+rank s) (selectAt s p v)
    else pad (width s (inc s v)-1) (forward s (selectAt s p v))

def gain (s : Spec) : Layers → Nat
  | .seed => 0
  | .one v => gain s v+(R s-2)
  | .both v => gain s v+(if R s=2 then 2 else R s-1)

theorem oldForward {p : T (n+1)} (o : Old (row s) p) : Old (row s) (forward s p) :=
  old_ap (old_u _) (old_pad _ o)

theorem oldAt {p : T (n+1)} (o : Old (row s) p) (v : Layers) :
    Old (row s) (selectAt s p v) := by
  induction v with
  | seed => exact o
  | one v ih => exact old_pad _ (oldForward ih)
  | both v ih =>
    rw [selectAt]
    split
    · exact old_pad _ ih
    exact old_pad _ (oldForward ih)

theorem atA (c : Scope s) (x p z u : T n) :
    Added (x ⬝ p) (R s) (U s ⬝ x ⬝ pad (R s) (forward s p) ⬝ z ⬝ u) :=
  before (head c p x u) (.ap (tip c _ _ _) (.refl _))

theorem atB (c : Scope s) (g : Acts a q) (h : 3 ≤ R s) (p z : T n) :
    Added (a ⬝ p) (R s) (B s a ⬝ pad (width s q-1) (forward s p) ⬝ z) := by
  obtain ⟨t,b,d⟩ := SingleBlankLayer.last c g h (pad (width s q-1) (forward s p))
  exact before (head c p a z) (.ap (d.trans (.ap (SingleTail.finish b) (.refl _))) (.refl _))

theorem atTwo (c : Scope s) (g : Acts a q) (h : R s=2) (p : T n) :
    Added (a ⬝ p) 2 (B s a ⬝ pad (cost s.w q+rank s) p) := by
  let j := pad (cost s.w q+rank s) p
  have i := SingleBlankLayer.prepare c g p
  exact shift (.ap (.refl _) i) (before (operands _ _ 2) (SingleBlankLayer.underTwo c h a j))

end FrontierResearch.SingleBlankChoice
