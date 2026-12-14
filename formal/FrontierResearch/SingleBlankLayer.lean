import FrontierResearch.SingleBlankTrigger

/-! The LD layer requires no trigger. Its final argument is the previous layer whenever there are at least three trailing copies. -/
namespace FrontierResearch.SingleBlankLayer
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

def amount (s : Spec) (q : Nat) := cost s.w q+rank s+q+R s
def width (s : Spec) (q : Nat) := amount s q+(R s-2)
def inc (s : Spec) : Layers → Nat
  | .seed | .one _ => R s
  | .both v => width s (inc s v)

def initial (s : Spec) (a x : T n) := spell (spell a x s.w) a s.w
def inside (s : Spec) (a x : T n) := list (a ⬝ initial s a x) (spell a x s.w) (R s)

theorem rewriteB (c : Scope s) (a y : T n) :
    Conv (B s a ⬝ y) (list (inside s a y) a (R s-2)) := by
  have m := c.r
  have e := fire c a (U s) y
  rw [show R s=R s-2+2 by omega,first,first] at e
  exact e.trans (carry (fire c _ _ _) a _)

theorem insideActs (c : Scope s) (u : Acts a q) (x : T n) :
    Added x (amount s q) (inside s a x) := by
  have g := SingleBlankTrigger.on u (operands (a ⬝ initial s a x) (spell a x s.w) (R s))
    (Nat.succ_pos _)
  have d := merge (single c (spell a x s.w) a) g
  have j := SingleBlankTrigger.send u d (by have := range s;omega)
  rw [amount,show cost s.w q+rank s+q+R s=cost s.w q+(rank s+(q+R s)) by omega]
  exact j

theorem whole (c : Scope s) (v : Acts a q) : Increases (B s a) (width s q) :=
  fun x => before (more (insideActs c v x) _ _) (rewriteB c a x)

theorem large (c : Scope s) (q : Nat) : 3 ≤ width s q := by
  have k := range s
  have i := c.r
  unfold width amount
  omega

theorem last (c : Scope s) (v : Acts a q) (k : 3 ≤ R s) (x : T n) :
    ∃ z, Added x (width s q-1) z ∧ Conv (B s a ⬝ x) (z ⬝ a) := by
  have h := rewriteB c a x
  rw [show R s-2=R s-3+1 by omega] at h
  refine ⟨_,?_,h⟩
  rw [show width s q-1=amount s q+(R s-3) by unfold width;omega]
  exact more (insideActs c v x) _ _

theorem acts (c : Scope s) (v : Layers) (x : T n) : Acts (eval s x v) (inc s v) := by
  induction v with
  | seed | one => exact basic c _
  | both v ih => exact fun y z => .push (whole c ih y) (.refl _)

theorem underTwo (c : Scope s) (h : R s=2) (a x : T n) :
    Conv (B s a ⬝ x) (a ⬝ initial s a x ⬝ spell a x s.w ⬝ spell a x s.w) := by
  have g := rewriteB c a x
  rw [inside,h] at g
  exact g

theorem withOne (v : Acts a q) (p z : T n) :
    Conv (spell a (pad (cost s.w q+rank s) p) s.w ⬝ z) (pad (rank s-1) p) := by
  have i := range s
  have h := trigger v s.w (pad (cost s.w q+rank s) p) z
  rw [show cost s.w q+rank s=cost s.w q+1+(rank s-1) by omega] at h ⊢
  exact remove _ _ h

theorem prepare (c : Scope s) (v : Acts a q) (p : T n) :
    Conv (initial s a (pad (cost s.w q+rank s) p)) p := by
  have h := single c (spell a (pad (cost s.w q+rank s) p) s.w) a
  have m := range s
  have k : ∀ {u y : T n}, Added u (rank s) y → ∃ z, Added (u ⬝ z) (rank s-1) y := by
    intro u y i
    rw [show rank s=rank s-1+1 by omega] at i
    exact strip i
  obtain ⟨z,b⟩ := k h
  exact SingleTail.finish (shift (withOne (s := s) v p z) b)

end FrontierResearch.SingleBlankLayer
