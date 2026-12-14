import FrontierResearch.SingleOneCriterion
import FrontierResearch.SingleHitDecision

/-! Decompose the suffix after the last DD. Layers are nonempty sequences of L and LD, starting with L. Here there are no leading copies and at least two trailing copies. -/
namespace FrontierResearch.SingleBlankBase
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


inductive Layers where
  | seed
  | one (v : Layers)
  | both (v : Layers)

def start : Option Word → Word
  | none => .start
  | some w => .L (.D (.D w))

def encode (a : Option Word) : Layers → Word
  | .seed => start a
  | .one v => .L (encode a v)
  | .both v => .D (.L (encode a v))

def B (s : Spec) (p : T n) := U s ⬝ p ⬝ U s

def eval (s : Spec) (x : T n) : Layers → T n
  | .seed => U s ⬝ x
  | .one v => U s ⬝ eval s x v
  | .both v => B s (eval s x v)

def rank (s : Spec) := match s.w with
  | .D _ => 2
  | _ => 1

structure Scope (s : Spec) where
  m : s.m=0
  r : 2 ≤ R s
  hasD : HasD s.w
  d : Nat
  balance : Balanced s.w (d+1)
  ending : (∃ w, s.w=.L w) ∨ (∃ w, s.w=.D (.L w))
  counts : 2 ≤ J s ∧ 1 ≤ D s

structure Data (s : Spec) extends Scope s where
  a : Option Word
  v : Layers
  word : s.w=encode a v
  t : Nat
  adds : ∀ {n} (x : T n), Added x t (base s a x)

variable {s : Spec} {w : Word} {a0 : Option Word}

theorem layers (h : Route a0 w) : ∃ v, w=encode a0 v := by
  induction h with
  | start => exact ⟨.seed,rfl⟩
  | resume => exact ⟨.seed,rfl⟩
  | single _ ih => obtain ⟨v,rfl⟩ := ih;exact ⟨.one v,rfl⟩
  | both _ ih => obtain ⟨v,rfl⟩ := ih;exact ⟨.both v,rfl⟩

theorem word (s : Spec) (a0 : Option Word) (v : Layers) (x : T n) :
    spell (U s) x (encode a0 v)=eval s (base s a0 x) v := by
  induction v with
  | seed => cases a0 <;> rfl
  | one v ih => rw [eval,← ih];rfl
  | both v ih => rw [eval,← ih];rfl

theorem writes (d : Data s) (x : T n) :
    spell (U s) x s.w=eval s (base s d.a x) d.v := by rw [d.word,word]

theorem noLead (c : Scope s) : M s=R s := by rw [M,c.m,Nat.zero_add];rfl
theorem count (c : Scope s) : C s=J s*R s+D s := by rw [C,SingleWordLoad.load,noLead c];rfl

theorem low (c : Scope s) : 5 ≤ C s := by
  obtain ⟨j,b⟩ := c.counts
  have h := Nat.mul_le_mul j c.r
  rw [count c];omega

theorem choose (h : s.m=0) (r : 2 ≤ R s) (u : HasD s.w) (v : SingleOneCriterion.Checks s) :
    Nonempty (Data s) := by
  obtain ⟨x,y,d,b⟩ := v
  obtain ⟨a,z⟩ := SingleOneTail.route _ _ x y
  have e : (∃ w, s.w=.L w) ∨ (∃ w, s.w=.D (.L w)) := by
    rcases SingleOneTail.ends z with g|f|g
    · exact .inr g
    · exact (u 0 f).elim
    exact .inl g
  let c : Scope s := ⟨h,r,u,d,SingleBalance.sound b,e,SingleOneTail.count u z⟩
  obtain ⟨l,p⟩ := layers z
  have q : ∃ t, ∀ {n} (x : T n), Added x t (base s a x) := by
    cases a with
    | none => exact ⟨0,fun x => .same (.refl _)⟩
    | some w =>
      obtain ⟨t,_,g⟩ := SingleInternal.appends (s := s) (by rw [noLead c];exact r) (by omega) u w
      exact ⟨_,g⟩
  obtain ⟨t,g⟩ := q
  exact ⟨⟨c,a,l,p,t,g⟩⟩

end FrontierResearch.SingleBlankBase
