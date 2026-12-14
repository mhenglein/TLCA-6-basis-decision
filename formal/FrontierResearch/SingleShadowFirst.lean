import FrontierResearch.SingleShadowTest

/-! The older arguments give independent offset conditions on a three-list body. -/
namespace FrontierResearch.SingleShadowFirst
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

/-- The older slots need negative offsets. Ignore the third here. -/
def earlier (j : Int) : Row → Bool
  | .leaf none => true
  | .leaf (some none) => decide (1≤j)
  | .leaf (some (some none)) => decide (2≤j)
  | .fork x y => earlier (j+1) x && earlier (j-1) y

theorem leftLoose {L : Query → Bool} {m : Bool} (h : L (.loose req (D+1))) :
    onLeft m L (.loose req D) := by
  simp only [onLeft,Bool.or_eq_true]
  exact .inl (.inl h)

theorem old (off : earlier D d)
    (hv : v = SingleFollow.fst ∨ v = SingleFollow.snd)
    (j : Int) (h : D ≤ j+(if v=SingleFollow.fst then 2 else 1)) :
    ask v d f (.loose false j) := by
  induction d generalizing D j f with
  | leaf i =>
    match i with
    | none => rcases hv with rfl|rfl <;> rfl
    | some none =>
      rcases hv with rfl|rfl
      · rfl
      simp [earlier] at off
      change D ≤ j+1 at h
      simp [ask,leaf];right; exact (Int.lt_or_eq_of_le (by omega)).imp_right Eq.symm
    | some (some none) =>
      rcases hv with rfl|rfl
      · simp [earlier] at off
        simp at h
        simp [ask,leaf];right; exact (Int.lt_or_eq_of_le (by omega)).imp_right Eq.symm
      rfl
  | fork x y ih jh =>
    rw [earlier,Bool.and_eq_true] at off
    rw [ask,Bool.and_eq_true]
    refine ⟨leftLoose (ih off.1 _ (by omega)),?_⟩
    rw [onRight,Bool.false_and]
    exact jh off.2 _ (by split <;> omega)

theorem skipped (q : Block) (j : Int) : earlier j (last q) := by
  induction q generalizing j with
  | leaf => rfl
  | fork _ _ u w => rw [last,earlier,u,w];rfl

theorem earlierFeed (P : List Block) (x : Row) (j : Int) :
    earlier j (feed x P) = earlier (j+P.length) x := by
  induction P generalizing x with
  | nil => simp [feed]
  | cons q P ih =>
    rw [feed,ih,earlier,skipped,Bool.and_true]
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_assoc]

def body (flip : Bool) (P Q R : List Block) :=
  nest flip P (Q++[dot]) (R++[dot])

theorem expand (flip : Bool) (P Q R : List Block) :
    body flip P Q R =
      .fork (feed (.fork (feed (letter flip) P)
        (.fork (feed (letter (!flip)) Q) hole)) R) hole := by
  unfold body nest
  rw [feed_append,feed_append]
  rfl

theorem first (P : List Block) (h : flip = false ∨ 1 ≤ Q.length + R.length) :
    earlier 0 (body flip P Q R) := by
  unfold body nest
  cases flip <;> simp [earlierFeed,letter,earlier,kr,gr] at h ⊢ <;> constructor <;> omega

end FrontierResearch.SingleShadowFirst
