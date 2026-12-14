import FrontierResearch.SingleTerms

/-! Supply a rightmost parameter to a receiver. Count exactly the
closed stages that are traversed, allowing arbitrary erased arguments. -/
namespace FrontierResearch.SingleDeliver
open T SingleWire SingleLength SingleGrade
open SingleTail (Form shift)
open SingleSeries (pad old_pad)

inductive Right (f : Form) : Nat → (T 1 → T 1) → Prop
  | here : Right f 0 id
  | more {j a p} : Known f a → Right f j p → Right f (j+1) (fun x => a ⬝ p x)

variable {f : Form} {a b : T 1} {p q : T 1 → T 1}

theorem layers (h : Right f j p) (i : Nat) : Right f (j+i) (fun x => pad i (p x)) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact .more (old_k _) ih

theorem send (h : Right f j p) (t : Known f b) :
    ∃ a, Known f a ∧ ∀ x, Added (b ⬝ p x) (R f*j) (a ⬝ x) := by
  induction h generalizing b with
  | here =>
    rw [Nat.mul_zero]
    exact ⟨_,t,fun _ => .same (.refl _)⟩
  | @more j v p o _ ih =>
    obtain ⟨a,u,e⟩ := ih (SingleTail.old_call o t)
    refine ⟨_,u,fun x => ?_⟩
    rw [Nat.mul_succ,Nat.add_comm]
    exact merge (SingleTail.all f v b (p x)) (e x)

theorem stack (f : Form) (b : T 1) (i : Nat) (t : Known f b) :
    ∃ a, Known f a ∧ ∀ x, Added (b ⬝ pad i x) (R f*i) (a ⬝ x) := by
  have e := send (layers .here i) t
  rw [Nat.zero_add i] at e
  exact e

end FrontierResearch.SingleDeliver
