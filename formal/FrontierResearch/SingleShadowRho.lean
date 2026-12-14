import FrontierResearch.SingleShadowLists

/-! An improved recursive path bound, charging one for an entire nonleaf perfect tree. -/
namespace FrontierResearch.SingleShadowRho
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

open SingleShadowSquare (node square)
open SingleShadowFirst (leftLoose)
open SingleShadowLists (fits blocks)
variable {u : Block}

def perfect : Block → Bool
  | .leaf _ => true
  | .fork a b => perfect a && same (last a) (last b)

theorem power (h : perfect u) : ∃ n, last u=node n := by
  induction u with
  | leaf => exact ⟨0,rfl⟩
  | fork a b ih _ =>
    rw [perfect,Bool.and_eq_true] at h
    obtain ⟨n,u⟩ := ih h.1
    exact ⟨n+1,by rw [last,← equal h.2,u];rfl⟩

theorem found (n : Nat) : perfect (square n) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [square,perfect,ih,self];rfl

/-- Replace a perfect nonleaf subtree by a block of cost one. -/
def rho : Block → Nat
  | .leaf _ => 0
  | .fork x y =>
    if perfect (.fork x y) then 1 else max (rho x - 1) (rho y + 1)

theorem base (h : rho u=0) : u=dot := by
  cases u with
  | leaf k => match k with | none => rfl
  | fork a b => rw [rho] at h;split at h <;> exfalso <;> omega

theorem one (n : Nat) : rho (square n) ≤ 1 := by
  cases n with
  | zero => decide
  | succ n =>
    have w := found (n+1)
    rw [square] at w ⊢
    rw [rho,if_pos w];decide

theorem smaller (u : Block) : rho u ≤ SingleInnerPath.delta u := by
  induction u with
  | leaf => exact Nat.le_refl _
  | fork a b p q =>
    rw [rho,SingleInnerPath.delta]
    split <;> omega

theorem loose (h : (rho u : Int) ≤ D) (f : List Row) :
    ask thd (last u) f (.loose false D) := by
  induction u generalizing D f with
  | leaf =>
    change (0 : Int) ≤ D at h
    change ask thd (.leaf thd) f _ = true
    rw [ask,Bool.or_eq_true]
    right
    simp [leaf]
    exact (Int.lt_or_eq_of_le h).imp_right Eq.symm
  | fork a b ih jh =>
    rw [rho] at h
    split at h
    · rename_i v
      obtain ⟨n,w⟩ := power v
      rw [w]
      exact SingleShadowSquare.loose _ _ _ _ (by omega) (by intro _;exfalso;omega)
    rw [last,ask,Bool.and_eq_true]
    refine ⟨leftLoose (ih (by omega) _),?_⟩
    rw [onRight,Bool.false_and]
    apply jh
    split <;> omega

theorem tight (h : rho u ≤ i+1) (f : List Row) :
    ask thd (last u) f (.tight i) := by
  induction u generalizing i f with
  | leaf => rfl
  | fork a b ih jh =>
    rw [rho] at h
    split at h
    · rename_i v
      obtain ⟨n,w⟩ := power v
      rw [w]
      exact SingleShadowSquare.tight _ _ _
    rw [last,ask,Bool.and_eq_true]
    refine ⟨ih (i:=i+1) (by omega) _,?_⟩
    simp only [onRight.eq_def]
    split
    · exact loose (by omega) _
    cases i with
    | zero => rw [base (u:=b) (by omega)];rfl
    | succ i => exact jh (i:=i) (by omega) _

theorem fit (h : rho u ≤ i+1) : fits u i :=
  fun _ => ⟨tight h _,loose (by omega) _⟩

open SingleInnerBase (rule)
open SingleInnerPath (occurs)

theorem sufficient (h : occurs rho Q = false) : blocks Q 0 := by
  induction Q with
  | nil => trivial
  | cons x Q ih =>
    rw [occurs,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
    have e := h.1
    exact ⟨fit (by omega),ih h.2⟩

theorem necessary (h : Complete (basis (rule Q))) : occurs rho Q := by
  cases Q with
  | nil =>
    have no := SingleInnerPath.necessary h
    contradiction
  | cons q Q =>
    cases w : occurs rho (q::Q) with
    | true => rfl
    | false =>
      have e := SingleShadowLists.check (P:=[]) (Q:=q::Q) (R:=[]) (flip:=true)
        (by trivial) (sufficient w) (by trivial) (.inr (by simp))
      exact (exclude e h).elim

end FrontierResearch.SingleShadowRho
