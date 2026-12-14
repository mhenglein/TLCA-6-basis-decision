import FrontierResearch.SinglePair3
import FrontierResearch.SinglePayload

/-! A decoder is a sequence of fixed operands appended to a linear
context. Each additional application reverses the depth parity. -/
namespace FrontierResearch.SingleDecode
open T SingleWire SingleGrade SingleLink SingleCompose3
open SingleTail (Form)
open SinglePair3 (PairKit)

def Stored (f : Form) (i : Bool) (p : T 1 → T 1) :=
  ∃ q, Link f i q ∧ ∀ z, Conv (q z) (p z)

variable {f : Form} {i : Bool} {p q : T 1 → T 1} {a : T 1}

theorem convert (h : Stored f i p) (e : ∀ z, Conv (p z) (q z)) : Stored f i q := by
  obtain ⟨_,l,r⟩ := h
  exact ⟨_,l,fun z => (r z).trans (e z)⟩

theorem app (h : Stored f i p) (t : Known f a) : Stored f (!i) (fun z => p z ⬝ a) := by
  obtain ⟨_,l,r⟩ := h
  exact ⟨_,.left t l,fun z => push (r z) _⟩

def data (s : PairKit f) (x y : T 1) := k ⬝ (s.P ⬝ x ⬝ y)

variable {s : PairKit f}

theorem left (h : Stored f i (fun z => data s (p z) (q z))) : Stored f (!i) p := by
  have v := app (app (app h (old_k _)) s.old) (old_k _)
  rw [Bool.not_not] at v
  refine convert v (fun z => ?_)
  have e := (push (push (k_two _ k) _) _).trans (push (s.pair (p z) (q z) s.e) k)
  exact e.trans (SingleTail.finish
    (extra (extra (extra (SingleLength.Added.same (s.wraps _)) _) _) _))

theorem right (h : Stored f i (fun z => data s (p z) (q z))) : Stored f i q := by
  have v := app (app h (old_k _)) (old_ap (old_k _) (old_k _))
  rw [Bool.not_not] at v
  refine convert v (fun z => ?_)
  have e := (push (k_two _ k) _).trans (s.pair (p z) (q z) (k ⬝ k))
  exact e.trans ((push (push (k_two _ _) _) _).trans (k_two _ _))

inductive Marker (s : PairKit f) : Nat → T 1 → Prop
  | first : Marker s 0 k
  | next {j m a} : Marker s j m → Known f a →
      (∀ z b, Conv (a ⬝ z ⬝ b) (m ⬝ data s z b)) → Marker s (j+1) a

theorem known (h : Marker s j a) : Known f a := by
  cases h with
  | first => exact old_k _
  | next _ o _ => exact o

theorem supply (s : PairKit f) (j : Nat) : ∃ a, Marker s j a := by
  induction j with
  | zero => exact ⟨_,.first⟩
  | succ _ ih =>
    obtain ⟨m,h⟩ := ih
    have t := third s.t s.fit (known h) (old_k _) (Link.right s.known .hole)
    obtain ⟨a,o,v⟩ := SingleBindOdd.abstract_one s.t s.v t
    exact ⟨_,.next h o (fun z b => (push (v z) b).trans (act s.t _ _ _ _))⟩

theorem peel (h : Marker s j a) (e : Stored f i (fun z => a ⬝ p z)) : Stored f (!i) p := by
  induction h generalizing i p with
  | first => exact convert (app e (old_k _)) (fun _ => k_two _ _)
  | @next j m a _ _ t ih =>
    have v := convert (app e (old_k _)) (fun z => t (p z) k)
    have b := ih (p := fun z => data s (p z) k) v
    rw [Bool.not_not] at b
    exact left (q := fun _ => k) b

end FrontierResearch.SingleDecode
