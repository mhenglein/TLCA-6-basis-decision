import FrontierResearch.SingleCycleTest

/-! Any number of right triples from two onwards, and a generalization. -/
namespace FrontierResearch.SingleCycleLists
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleTimeBase
open SingleFollowHead (headK excludes obstruction)
open TriadRows (kr gr hole)
open LastBlock (last basis)
open SingleShape (Block dot)
open SingleShadowBase (same equal)
variable {c d x y : Row} {a b p t z q : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {w : Block} {v : V 3} {D : Int} {cut : Row → Bool}
open SingleCycleBase

open SingleCyclePrice SingleCycleBody SingleCycleTest
open SingleShadowBase (self)
variable {f : List Row}

def grow (w : Block) : Nat → Row
  | 0 => core
  | i+1 => .fork (grow w i) (target w)

theorem absent (w : Block) (old : v=SingleFollow.fst ∨ v=SingleFollow.snd) :
    price noneOf v (last w) f D := by
  induction w generalizing f D with
  | leaf => rcases old with rfl|rfl <;> rfl
  | fork x y ih jh =>
    rw [last,price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    exact .inr ⟨ih,jh⟩

theorem prior (w : Block) (n : Nat) (old : v=SingleFollow.fst ∨ v=SingleFollow.snd)
    (m : 0 ≤ D) : price noneOf v (grow w n) f D := by
  induction n generalizing D with
  | zero =>
    rw [grow,core,price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    refine .inr ⟨?_,?_⟩
    · simp only [price,Bool.or_eq_true]
      exact .inr (decide_eq_true (by omega))
    rw [price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    refine .inr ⟨?_,?_⟩
    · simp only [kr,price,Bool.or_eq_true]
      exact .inr (decide_eq_true (by split <;> omega))
    rcases old with rfl|rfl <;> rfl
  | succ n ih =>
    rw [grow,price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    exact .inr ⟨ih (by omega),absent (.fork w (.fork dot dot)) old⟩

theorem oldOK (w : Block) (n : Nat) (old : v=SingleFollow.fst ∨ v=SingleFollow.snd) :
    price noneOf v (body (grow w n) w) [] (-2) := by
  rw [SingleCycleBody.body,price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine .inr ⟨?_,absent (.fork w (.fork dot dot)) old⟩
  rw [price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact .inr ⟨prior w n old (by decide),absent (.fork w (.fork dot dot)) old⟩

theorem index (w : Block) (s : 0 ≤ D) : price (token w) thd (target w) f D := by
  rw [target,price,Bool.or_eq_true,Bool.and_eq_true]
  exact .inl ⟨self _,decide_eq_true s⟩

theorem more (w : Block) (n : Nat) (k : 2≤D) :
    price (token w) thd (grow w n) [] D := by
  induction n generalizing D with
  | zero =>
    rw [grow,core,price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    refine .inr ⟨rfl,?_⟩
    rw [price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    refine .inr ⟨rfl,?_⟩
    simp only [hole,price,Bool.or_eq_true]
    exact .inr (decide_eq_true (by simp;split <;> omega))
  | succ n ih =>
    rw [grow,price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    exact .inr ⟨ih (by omega),index w (by split <;> omega)⟩

theorem repeated (n : Nat) (ok : fine w) :
    ¬ Complete (basis (body (grow w (n+1)) w)) := by
  apply exclude
  rw [test,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨oldOK _ _ (.inl rfl),oldOK _ _ (.inr rfl)⟩,ok⟩,?_⟩
  rw [prefixOK,Bool.or_eq_true]
  apply Or.inl
  rw [grow,price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact .inr ⟨more _ _ (by decide),index w (by split <;> decide)⟩

theorem triples (n : Nat) : ¬ Complete (basis (body (grow dot n) dot)) := by
  cases n with
  | zero => exact exclude (by decide)
  | succ n => exact repeated n (by decide)

end FrontierResearch.SingleCycleLists
