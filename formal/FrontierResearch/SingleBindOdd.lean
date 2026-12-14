import FrontierResearch.SingleTSwap

/-! Abstract one occurrence at odd depth. At even depth one more
fixed operator can always be placed outside the expression. -/
namespace FrontierResearch.SingleBindOdd
open T SingleWire SingleGrade SingleLink SingleCompose3

def Real (f : SingleTail.Form) (p : T 1 → T 1) :=
  ∃ a, Known f a ∧ ∀ x, Conv (a ⬝ x) (p x)

def Want (f : SingleTail.Form) : Bool → (T 1 → T 1) → Prop
  | true, p => Real f p
  | false, p => ∀ a, Known f a → Real f (fun x => a ⬝ p x)

variable {f : SingleTail.Form} {p : T 1 → T 1}

theorem build (t : Three f) (v : Turn f) (h : Link f i p) : Want f i p := by
  induction h with
  | hole => exact fun a o => ⟨a,o,fun _ => .refl _⟩
  | @left i a p o _ ih =>
    cases i with
    | false =>
      obtain ⟨b,g,r⟩ := ih _ (oldL v o)
      exact ⟨_,g,fun x => (r x).trans (v.turn _ _)⟩
    | true =>
      intro b u
      obtain ⟨c,d,r⟩ := ih
      refine ⟨_,oldG t u (oldL v o) d,fun x => ?_⟩
      exact (act t _ _ _ x).trans (arg b ((v.turn a _).trans (push (r x) a)))
  | @right i a p o _ ih =>
    cases i with
    | false => exact ih a o
    | true =>
      intro b u
      obtain ⟨c,d,r⟩ := ih
      exact ⟨_,oldG t u o d,fun x => (act t _ _ _ x).trans (arg b (arg a (r x)))⟩

theorem abstract_one (t : Three f) (v : Turn f) (h : Link f true p) : Real f p :=
  build t v h

end FrontierResearch.SingleBindOdd
