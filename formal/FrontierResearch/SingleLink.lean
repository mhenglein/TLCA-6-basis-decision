import FrontierResearch.SingleTMark

/-! Linear contexts with one tracked hole. A true bit denotes an odd
number of edges from the root. -/
namespace FrontierResearch.SingleLink
open T SingleWire SingleLength SingleGrade
open SingleTail (Form old_call)
open SingleSeries (pad old_pad)

inductive Link (f : Form) : Bool → (T 1 → T 1) → Prop
  | hole : Link f false id
  | left {i a p} : Known f a → Link f i p → Link f (!i) (fun x => p x ⬝ a)
  | right {i a p} : Known f a → Link f i p → Link f (!i) (fun x => a ⬝ p x)

def Fit (f : Form) := f.ps.length%2 = (if f.swap then 0 else 1) ∧
  f.qs.length%2 = (if f.swap then 0 else 1)

variable {f : Form} {a b : T 1} {p q : T 1 → T 1} {i j : Bool}

theorem old (h : Link f i p) (t : Known f a) : Known f (p a) := by
  induction h with
  | hole => exact t
  | left e _ ih => exact old_ap ih e
  | right e _ ih => exact old_ap e ih

theorem nest (h : Link f i p) (v : Link f j q) : Link f (i ^^ j) (fun x => p (q x)) := by
  induction h with
  | hole => simpa using v
  | @left i _ _ e _ ih =>
    rw [show (!i ^^ j) = !(i ^^ j) by cases i <;> cases j <;> rfl]
    exact .left e ih
  | @right i _ _ e _ ih =>
    rw [show (!i ^^ j) = !(i ^^ j) by cases i <;> cases j <;> rfl]
    exact .right e ih

theorem pads (h : Link f i p) (n : Nat) :
    Link f (if n%2 = 0 then i else !i) (fun x => pad n (p x)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show (if (n+1)%2 = 0 then i else !i) = !(if n%2 = 0 then i else !i) by
      split <;> split <;> simp <;> omega]
    exact .right (old_k _) ih

theorem even_pad (h : Link f i p) (e : n%2 = 0) :
    Link f i (fun x => pad n (p x)) := by
  have v := pads h n
  rw [if_pos e] at v
  exact v

theorem odd_pad (h : Link f i p) (e : n%2 = 1) :
    Link f (!i) (fun x => pad n (p x)) := by
  have v := pads h n
  rw [if_neg (by omega : ¬ n%2 = 0)] at v
  exact v

theorem inner (e : Fit f) (h : Link f i p) (t : Known f b) :
    Link f i (fun x => W f (p x) b) := by
  have v := e.2
  unfold W SingleTail.call SingleTail.pair
  cases s : f.swap with
  | true =>
    simp only [s,if_true] at v ⊢
    have a := Link.left (old_pad f.ps.length t) (.right (old_u _) (even_pad h v))
    rw [Bool.not_not] at a
    exact a
  | false =>
    simp only [s,Bool.false_eq_true,if_false] at v ⊢
    have a := Link.right (old_ap (old_u _) (old_pad f.ps.length t)) (odd_pad h v)
    rw [Bool.not_not] at a
    exact a

theorem outer (e : Fit f) (t : Known f a) (h : Link f i p) :
    Link f (!i) (fun x => W f a (p x)) := by
  have v := e.1
  unfold W SingleTail.call SingleTail.pair
  cases s : f.swap with
  | true =>
    simp only [s,if_true] at v ⊢
    exact .right (old_ap (old_u _) (old_pad _ t)) (even_pad h v)
  | false =>
    simp only [s,Bool.false_eq_true,if_false] at v ⊢
    have a := Link.left (old_pad f.qs.length t) (.right (old_u _) (odd_pad h v))
    rw [Bool.not_not] at a
    exact a

end FrontierResearch.SingleLink
