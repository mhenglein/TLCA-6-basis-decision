import FrontierResearch.SingleBlankReach

/-! Allocate control slots before choosing a receiver. Any selector of fixed finite width suffices to recover the action of the stripped prefix. -/
namespace FrontierResearch.SingleBlankPass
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

open SingleBlankReach (Safe ready)
open SingleOnePass (Free recover)
open SingleWordChain (controls)
open SingleWordPeel (Supply)
open SingleOneTail (term)

theorem spare (c : Supply s) {p : T 3} (o : Known s p) (j : Nat) :
    ∃ q, Known s q ∧ ∀ x, Added (p ⬝ x) (j*controls s) (q ⬝ x) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨_,o,fun x => .same (.refl _)⟩
  | succ j ih =>
    rw [Nat.succ_mul]
    obtain ⟨q,v,h⟩ := ih
    obtain ⟨a,k,r⟩ := SingleWordPeel.pack c v
    exact ⟨_,k,fun x => merge (h x) (r x)⟩

theorem bottom (d : Data s) (c : Supply s) (sel : Select s d.v i) :
    Free s (base s d.a) := by
  intro l p o
  obtain ⟨a,z,t⟩ := sel o
  let b := R s+i*controls s+l
  have m : i ≤ b := by
    have := Nat.le_mul_of_pos_right i (SingleWordPeel.positive s)
    unfold b;omega
  obtain ⟨g,h,r⟩ := c.flip (b-i) z
  obtain ⟨q,k,w⟩ := spare c (allowed (old_u _) h) i
  refine ⟨q,k,fun {x y} e => ?_⟩
  have j := merge (merge (give s (U s) g x) (w x)) e
  rw [SingleBlankBase.writes d,show R s+i*controls s+l=b-i+i by unfold b at *;omega] at j
  obtain ⟨u,v,f⟩ := SingleOnePass.take j
  exact t (shift (r v) f)

theorem full (c : Free s id) : Free s (term s s.w) := by
  intro l p o
  obtain ⟨q,k,r⟩ := c (R s+l) o
  exact ⟨_,allowed (old_u _) k,fun e => r (merge (give s (U s) q _) e)⟩

theorem carries {p a : T 3} (h : ∀ x, Added (x ⬝ p) j (a ⬝ x)) (w : Word) (x : T 3) :
    Added (x ⬝ p) (lefts w*(j+1)+rights w-1) (spell a x w) := by
  induction w with
  | start => rw [lefts,rights,Nat.one_mul,Nat.add_zero,Nat.add_sub_cancel];exact h _
  | L w ih =>
    have z : lefts w ≤ lefts w*(j+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have t := positive w
    have v := merge (.push ih (.refl _)) (h _)
    rw [lefts,rights,Nat.succ_mul,show lefts w*(j+1)+(j+1)+rights w-1 =
      lefts w*(j+1)+rights w-1+1+j by omega]
    exact v
  | D w ih =>
    have z : lefts w ≤ lefts w*(j+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have t := positive w
    rw [lefts,rights,show lefts w*(j+1)+(rights w+1)-1 =
      lefts w*(j+1)+rights w-1+1 by omega]
    exact .push ih (.refl _)

end FrontierResearch.SingleBlankPass
