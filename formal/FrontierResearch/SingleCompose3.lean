import FrontierResearch.SingleLink

/-! Threefold composition from an odd wrapper. Its parameter positions
are even, odd, even in either order of the two older names. -/
namespace FrontierResearch.SingleCompose3
open T SingleWire SingleLength SingleGrade SingleLink
open SingleTail (Form shift old_call)
open SingleSeries (pad old_pad)

structure Three (f : Form) where
  e : T 1
  known : Known f e
  wrap : Wraps e (3*R f)

variable {f : Form} {a b c : T 1} {p : T 1 → T 1} {i : Bool}

theorem obtain_three (o : Odds f) (e : R f % 2 = 1) : Nonempty (Three f) := by
  obtain ⟨a,v,w⟩ := o (3*R f) (by omega)
  exact ⟨⟨a,v,w⟩⟩

variable (t : Three f)
def G (t : Three f) (a b c : T 1) := W f c (W f b (W f a t.e))

theorem oldG (ha : Known f a) (hb : Known f b) (hc : Known f c) :
    Known f (G t a b c) := old_call hc (old_call hb (old_call ha t.known))

theorem act (a b c x : T 1) : Conv (G t a b c ⬝ x) (a ⬝ (b ⬝ (c ⬝ x))) := by
  have v := merge (merge (SingleTail.all f a t.e (b ⬝ (c ⬝ x)))
    (SingleTail.all f b (W f a t.e) (c ⬝ x))) (SingleTail.all f c (W f b (W f a t.e)) x)
  rw [show R f+R f+R f = 3*R f by omega] at v
  exact SingleTail.finish (shift (t.wrap _) v)

theorem first (e : Fit f) (l : Link f i p) (hb : Known f b) (hc : Known f c) :
    Link f i (fun x => G t (p x) b c) := by
  have a := outer e hc (outer e hb (inner e l t.known))
  rw [Bool.not_not] at a
  exact a

theorem third (e : Fit f) (ha : Known f a) (hb : Known f b) (l : Link f i p) :
    Link f i (fun x => G t a b (p x)) :=
  inner e l (old_call hb (old_call ha t.known))

def prefixK (t : Three f) (a : T 1) : Nat → T 1
  | 0 => a
  | j+1 => G t (prefixK t a j) k k

theorem old_prefix (o : Known f a) (j : Nat) : Known f (prefixK t a j) := by
  induction j with
  | zero => exact o
  | succ j ih => exact oldG _ ih (old_k _) (old_k _)

theorem link_prefix (e : Fit f) (l : Link f i p) (j : Nat) :
    Link f i (fun x => prefixK t (p x) j) := by
  induction j with
  | zero => exact l
  | succ j ih => exact first _ e ih (old_k _) (old_k _)

theorem prefix_act (a x : T 1) (j : Nat) :
    Conv (prefixK t a j ⬝ x) (a ⬝ pad (2*j) x) := by
  induction j generalizing x with
  | zero => rw [Nat.mul_zero]; exact .refl _
  | succ j ih =>
    rw [Nat.mul_succ,pad_add]
    exact (act _ _ _ _ _).trans (ih _)

/-- The parameter occurs at even depth in the literal term. -/
structure Turn (f : Form) where
  L : T 1 → T 1
  link : Link f false L
  turn : ∀ a x, Conv (L a ⬝ x) (x ⬝ a)

theorem oldL (v : Turn f) (o : Known f a) : Known f (v.L a) :=
  SingleLink.old v.link o

end FrontierResearch.SingleCompose3
