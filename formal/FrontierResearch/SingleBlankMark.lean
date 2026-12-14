import FrontierResearch.SingleBlankDelay

/-! A repeated D leaves a literal occurrence of the multiplier. Its position is independent of the trigger and of the terms in the preceding slots. -/
namespace FrontierResearch.SingleBlankMark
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

open SingleBlankChoice (selectAt forward fixed gain leading seed tip oldForward oldAt)

open SingleBlankPeel (phase small arg oldArg)
open SingleWordChain (Known All Delay)
open SinglePump (Deep)

open SingleOnePass (take)
open SingleBlankDepth (delay)

open SingleBlankSelect (Select High)

inductive Double : Word → Prop
  | start {t} : Double (.D (.D t))
  | left {t} : Double t → Double (.L t)
  | right {t} : Double t → Double (.D t)

theorem has (u : Word) (v : Layers) : Double (encode (some u) v) := by
  induction v with
  | seed => exact .left .start
  | one _ ih => exact .left ih
  | both _ ih => exact .right (.left ih)

def Slot (a : T n) (w : Word) (i j : Nat) := ∀ x z,
  ∃ t, Added x i t ∧ Added (t ⬝ a) j (spell a x w ⬝ z)

theorem position (c : Scope s) (p : Double w) :
    ∃ i j, ∀ x : T n, Slot (U s ⬝ x) w i j := by
  induction p with
  | @start t =>
    refine ⟨cost t (R s)+1,1,fun x y z => ?_⟩
    exact ⟨_,trigger (basic c x) t y (U s ⬝ x),.push (.same (.refl _)) (.refl _)⟩
  | @left w _ ih =>
    obtain ⟨i,j,r⟩ := ih
    refine ⟨i,j+R s,fun x y z => ?_⟩
    obtain ⟨t,a,b⟩ := r x y (spell x z s.w)
    exact ⟨_,a,before (more b _ _) (fire c x (spell (U s ⬝ x) y w) z)⟩
  | right _ ih =>
    obtain ⟨i,j,r⟩ := ih
    refine ⟨i,j+1,fun x y z => ?_⟩
    obtain ⟨t,a,b⟩ := r x y (U s ⬝ x)
    exact ⟨_,a,.push b (.refl _)⟩

theorem firstB (c : Scope s) (h : R s=2) (e : s.w=.L w)
    (m : Slot (U s ⬝ x) s.w i j) (p : T n) :
    ∃ t, Added p i t ∧ Added (t ⬝ (U s ⬝ x)) (j+4) (B s (U s ⬝ x) ⬝ p) := by
  let a := U s ⬝ x
  let Q := spell a p s.w
  have g := SingleBlankLayer.underTwo c h a p
  have r := SingleBlankTrigger.on (basic c x) (before (operands _ _ 2) g) (by decide)
  rw [h] at r
  have l : SingleBlankLayer.initial s a p=Q ⬝ spell Q a w := by
    unfold SingleBlankLayer.initial Q
    rw [e];rfl
  rw [l] at r
  obtain ⟨t,f,v⟩ := m p (spell Q a w)
  exact ⟨_,f,merge v r⟩

theorem atL (d : Data s) (u : All s) (h : R s=2) (e : s.w=.L w)
    (r : Double s.w) : High s (.both .seed) := by
  obtain ⟨i,j,g⟩ := position (n := 3) d.toScope r
  intro l
  refine ⟨l,Nat.le_refl _,?_⟩
  intro p o
  obtain ⟨a,k,t⟩ := delay d u (j+3+l) (old_pad (R s) o)
  refine ⟨_,old_pad i k,fun {x y} b => ?_⟩
  obtain ⟨z,v,f⟩ := firstB d.toScope h e (g x) (pad i a)
  have m := shift (Conv.ap (SingleTail.finish v) (.refl _)) (merge f b)
  rw [show j+4+l=j+3+l+1 by omega] at m
  obtain ⟨_,a',b'⟩ := SingleOnePass.take m
  obtain ⟨_,r'⟩ := strip (shift (t a') b')
  exact (zero r').trans (tip d.toScope _ _ _)

end FrontierResearch.SingleBlankMark
