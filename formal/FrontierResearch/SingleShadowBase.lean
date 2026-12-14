import FrontierResearch.SingleFollowHead
import FrontierResearch.SingleYield

/-! A maximal pass protects a K residue. A path in the right hand side remembers earlier passes. -/
namespace FrontierResearch.SingleShadowBase
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}

open SingleYield (ap)

def Top (c : Row) (p t : Raw) : Prop :=
  headK c p ∧ (headK c t → Path c p (.k ⋄ t))

/-- After any i < j operands the term has a K with one argument at the head.
At i = j−1 its argument must be t if t is itself K-headed. -/
def Tower (c : Row) (t : Raw) : Nat → Raw → Prop
  | 0, _ => True
  | 1, p => Top c p t
  | j+2, p => headK c p ∧ ∀ other, Tower c t (j+1) (p ⋄ other)

def Limit (c : Row) (p t : Raw) (e r : List Raw) (j : Nat) : Prop :=
  e.length ≤ r.length+j ∧ (e.length = r.length+j → Tower c t j p)

def Shorter (c : Row) (N : Nat) := ∀ {p t : Raw} {e r : List Raw} {n : Nat},
  Pass c p t e r n → n<N → Limit c (p ⋄ t) t e r 1

theorem top (h : Tower c t (j+1) p) : headK c p := by
  cases j <;> exact h.1

theorem early (v : Path c p other) (h : headK c other) : headK c p := by
  obtain ⟨w,r⟩ := h
  exact ⟨_,SingleArity.trans v r⟩

theorem before (v : Path c p other) (h : Tower c t j other) : Tower c t j p := by
  induction j generalizing p other with
  | zero => trivial
  | succ j ih =>
    cases j with
    | zero => exact ⟨early v h.1, fun f => SingleArity.trans v (h.2 f)⟩
    | succ j =>
      refine ⟨early v h.1, fun y => ?_⟩
      exact ih (ap v y) (h.2 y)

theorem backwards (v : Path c p other) (h : Limit c other t e r j) :
    Limit c p t e r j := ⟨h.1,fun e => before v (h.2 e)⟩

theorem down (other : Limit c p t (z::e) r (j+2)) :
    Limit c (p ⋄ z) t e r (j+1) := by
  obtain ⟨a,b⟩ := other
  rw [List.length_cons] at a b
  exact ⟨by omega,fun _ => (b (by omega)).2 z⟩

theorem up (other : Limit c (p ⋄ z) z e s 1) (v : Limit c z t s r (j+1)) :
    Limit c (p ⋄ z) t e r (j+2) := by
  obtain ⟨a,b⟩ := other
  obtain ⟨x,y⟩ := v
  refine ⟨by omega,fun _ => ?_⟩
  have h : Top c (p ⋄ z) z := b (by omega)
  have hv := y (by omega)
  exact ⟨h.1,fun z' => before (SingleArity.trans (ap (h.2 (top hv)) z') (.more .k .done)) hv⟩

theorem zero (other : Limit c (p ⋄ z) z e s 1) (v : s.length ≤ r.length)
    (w : s.length=r.length → ¬headK c t) : Limit c (p ⋄ z) t e r 1 := by
  obtain ⟨a,b⟩ := other
  refine ⟨by omega,fun _ => ?_⟩
  have h : Top c (p ⋄ z) z := b (by omega)
  exact ⟨h.1,fun m => (w (by omega) m).elim⟩

def same : Row → Row → Bool
  | .leaf i, .leaf j => decide (i=j)
  | .fork a b, .fork x y => same a x && same b y
  | _, _ => false

theorem equal (h : same q x) : q=x := by
  induction q generalizing x with
  | leaf i =>
    cases x with
    | leaf j => rw [same,decide_eq_true_eq] at h;rw [h]
    | fork => contradiction
  | fork _ _ other w =>
    cases x with
    | leaf => contradiction
    | fork => rw [same,Bool.and_eq_true] at h; rw [other h.1,w h.2]

theorem self (q : Row) : same q q = true := by
  induction q with
  | leaf => simp [same]
  | fork _ _ other g => rw [same,other,g];rfl

def reserved (c : Row) (a b t : Raw) (f : List Row) :=
  ∀ q ∈ f, ¬headK c (run a b t q)

theorem reserve (h : reserved c a b t f) (v : Pass c (run a b t q) other e r n) :
    reserved c a b t (q::f) := by
  intro y e j
  rcases List.mem_cons.mp e with rfl|w
  · exact excludes j v
  exact h _ w j

theorem forbid (h : reserved c a b t f) (v : f.any (same q)) :
    ¬ headK c (run a b t q) := by
  obtain ⟨x,m,w⟩ := List.any_eq_true.mp v
  cases equal w
  exact h _ m

theorem cost (other : Shorter c N) (h : reserved c a b t f)
    (v : Pass c (run a b t x) (run a b t y) e r n) (w : n<N) :
    e.length ≤ r.length + (if f.any (same (.fork x y)) then 0 else 1) := by
  have d := other v w
  split
  · rename_i r'
    have s := forbid h r'
    have g : e.length ≠ r.length+1 := fun l => s (top (d.2 l))
    have := d.1
    omega
  exact d.1

end FrontierResearch.SingleShadowBase
