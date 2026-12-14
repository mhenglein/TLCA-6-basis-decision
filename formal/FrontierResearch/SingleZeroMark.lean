import FrontierResearch.SingleZeroLeft

/-! An A places its child second. The innermost L preserves this entry through any B, with no uniformity assumption on other slots. -/
namespace FrontierResearch.SingleZeroMark
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers Scope B eval rank)
open SingleLength (Added merge before)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (Acts cost)
open SingleBlankLayer (width inc acts)
variable {v : Layers}
open SingleBlankTrigger (fire)
open SingleZeroFrame (Frame)
variable {b : Frame s}
open SingleZeroList (start)
open SingleBlankTrigger (single)
open SingleBlankLayer (initial)
open SingleMany (more operands)

def Has (a z : T 1) (q : Nat) := ∀ y p, ∃ u, Added (y ⬝ u ⬝ z) (q-1) (a ⬝ y ⬝ p)

theorem atA (c : Scope s) (x : T 1) : Has (U s ⬝ x) x (R s) := by
  intro y p
  refine ⟨spell x p s.w,?_⟩
  have u := fire c x y p
  rw [R,SingleMany.first] at u
  exact before (operands _ _ _) u

theorem through (g : Acts a q) (h : Has a z q) (r : 2 ≤ q)
    (w : Word) (x y : T 1) :
    ∃ u, Added (x ⬝ u ⬝ z) (cost w q-1) (spell a x w ⬝ y) := by
  induction w generalizing y with
  | start =>
    rw [cost,lefts,rights,Nat.one_mul,Nat.add_zero]
    exact h _ _
  | L w ih =>
    obtain ⟨p,v⟩ := SingleLength.strip (g (spell a x w) y)
    obtain ⟨u,t⟩ := ih p
    have m := Nat.le_mul_of_pos_left q (positive w)
    refine ⟨u,?_⟩
    rw [cost,lefts,rights,Nat.succ_mul,
      show lefts w*q+q+rights w-1=cost w q-1+q by unfold cost;omega]
    exact merge t v
  | D w ih =>
    obtain ⟨u,t⟩ := ih a
    have m := Nat.le_mul_of_pos_left q (positive w)
    refine ⟨u,?_⟩
    rw [cost,lefts,rights,show lefts w*q+(rights w+1)-1=cost w q-1+1 by unfold cost;omega]
    exact .push t (.refl _)

theorem atB (c : Scope s) (g : Acts a q) (h : Has a z q) (r : 2 ≤ q) :
    Has (B s a) z (width s q) := by
  intro x y
  let Q := spell a x s.w
  have m := SingleBlankTrigger.on g (operands (a ⬝ initial s a x) Q (R s)) (Nat.succ_pos _)
  have k := merge (single c Q a) m
  have p := SingleBlankTrigger.range s
  rw [show rank s+(q+R s)=rank s+(q+R s)-1+1 by omega] at k
  obtain ⟨b,j⟩ := SingleLength.strip k
  obtain ⟨u,t⟩ := through g h r s.w x b
  have f := before (more (merge t j) a (R s-2)) (SingleBlankLayer.rewriteB c a x)
  refine ⟨u,?_⟩
  have a' : q ≤ cost s.w q := Nat.le_trans (Nat.le_mul_of_pos_left _ (positive _)) (Nat.le_add_right _ _)
  rw [show width s q-1=cost s.w q-1+(rank s+(q+R s)-1)+(R s-2)+1 by
    unfold SingleBlankLayer.width SingleBlankLayer.amount;omega]
  exact .push f (.refl _)

def child : Layers → Option Layers
  | .seed => none
  | .one v => some v
  | .both v => child v

def get (s : Spec) (v : Layers) (x : T 1) :=
  match child v with
  | none => x
  | some v => eval s x v

theorem large (c : Scope s) (v : Layers) : 2 ≤ inc s v := by
  cases v with
  | seed | one => exact c.r
  | both _ => exact Nat.le_trans (by decide) (SingleBlankLayer.large c _)

theorem has (c : Scope s) (v : Layers) (x : T 1) :
    Has (eval s x v) (get s v x) (inc s v) := by
  induction v with
  | seed | one => exact atA c _
  | both v ih => exact atB c (acts c v x) ih (large c v)

end FrontierResearch.SingleZeroMark
