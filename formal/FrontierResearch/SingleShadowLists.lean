import FrontierResearch.SingleShadowSquare

/-! Unbounded simultaneous lists before, within and after the inner call. -/
namespace FrontierResearch.SingleShadowLists
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleShadowBase

open SingleShadowAsk SingleShadowTest
open SingleShape (Block dot letter nest feed_append)
open LastBlock (last feed basis)
variable {P Q R : List Block} {D : Int} {req flip : Bool}

open SingleShadowFirst (body expand first)
open SingleShadowSquare (square)

/-- At list position i the index is the number of blocks passed
from the right, including the surrounding lists but skipping final dots. -/
def fits (q : Block) (i : Nat) :=
  ∀ f, ask thd (last q) f (.tight i) ∧ ask thd (last q) f (.loose false (↑i+1))

def blocks : List Block → Nat → Prop
  | [], _ => True
  | q::qs, i => fits q (i+qs.length) ∧ blocks qs i

theorem squares (h : ∀ q ∈ Q, ∃ n, q=square n) (j : Nat) : blocks Q j := by
  induction Q with
  | nil => trivial
  | cons q qs ih =>
    have e := h q (.head _)
    obtain ⟨n,rfl⟩ := e
    refine ⟨fun f => ⟨SingleShadowSquare.tight _ _ _,?_⟩,ih (fun x a => h _ (.tail _ a))⟩
    exact SingleShadowSquare.loose _ _ _ _ (by omega) (by intro _; exfalso; omega)

theorem compose {q : Block}
    (left : ask thd d f (.tight (j+2))) (right : fits q j) :
    ask thd (.fork d (last q)) f (.tight (j+1)) := by
  rw [ask,Bool.and_eq_true]
  refine ⟨left,?_⟩
  simp only [onRight.eq_def,Int.natCast_add,Int.natCast_one]
  split
  · exact (right _).2
  exact (right _).1

theorem spine (h : blocks Q j) (start : ask thd d f (.tight (j+Q.length+1))) :
    ask thd (feed d Q) f (.tight (j+1)) := by
  induction Q generalizing d with
  | nil => exact start
  | cons x Q ih =>
    apply ih h.2
    rw [List.length_cons,← Nat.add_assoc] at start
    exact compose start h.1

theorem endDot (h : blocks Q j) (start : ask thd d f (.tight (j+Q.length+1))) :
    ask thd (.fork (feed d Q) hole) f (.tight j) := by
  rw [ask,Bool.and_eq_true]
  refine ⟨spine h start,?_⟩
  simp only [onRight.eq_def]
  split
  · cases j with
    | zero => rfl
    | succ j =>
      change leaf (.loose false (↑(j+1 : Nat))) = true
      rw [leaf, Bool.or_eq_true]
      exact .inl (decide_eq_true (by omega))
  cases j <;> rfl

theorem different (flip : Bool) (j : Nat) (f : List Row) :
    ask thd (letter flip) f (.tight j) := by
  cases flip <;> rfl

theorem third (p : blocks P (R.length+1)) (q : blocks Q R.length)
    (r : blocks R 0) (flip : Bool) :
    ask thd (body flip P Q R) [] (.tight 0) := by
  rw [expand]
  apply endDot r
  rw [Nat.zero_add,ask,Bool.and_eq_true]
  refine ⟨spine p (different _ _ _),?_⟩
  exact endDot q (different _ _ _)

theorem check (p : blocks P (R.length+1)) (q : blocks Q R.length)
    (r : blocks R 0) (a : flip = false ∨ 1 ≤ Q.length + R.length) :
    test (body flip P Q R) := by
  have h := first P a
  rw [test,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨SingleShadowFirst.old h (.inl rfl) _ (by decide),
    SingleShadowFirst.old h (.inr rfl) _ (by decide)⟩, third p q r _⟩

theorem negative (p : ∀ z ∈ P, ∃ n, z=square n) (q : ∀ z ∈ Q, ∃ n, z=square n)
    (r : ∀ z ∈ R, ∃ n, z=square n) (a : flip = false ∨ 1 ≤ Q.length + R.length) :
    ¬ Complete (basis (body flip P Q R)) :=
  exclude (check (squares p _) (squares q _) (squares r _) a)

end FrontierResearch.SingleShadowLists
