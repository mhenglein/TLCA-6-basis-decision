import FrontierResearch.SingleShadowRho

/-! A sharp test on arbitrary mixtures of perfect blocks and chains of fixed perfect factors. -/
namespace FrontierResearch.SingleShadowDecision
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

open SingleInnerBase (rule)
open SingleInnerPath (occurs)
open SingleInnerDecision (score right rightCost)
open SingleInnerChain (Chain wt heightChain)
open SingleShadowRho (rho one necessary)
open SingleShadowSquare (square)

/-- At each link the left factor is the perfect tree of height n. -/
def chain (n : Nat) : Nat → Block
  | 0 => dot
  | h+1 => .fork (square n) (chain n h)

theorem small (n h : Nat) : rho (chain n h) ≤ h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    have e := one n
    rw [chain,rho]
    split <;> omega

theorem leafChain (h : Nat) : chain 0 h = right h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [chain,ih];rfl

theorem weighted (n h : Nat) : Chain (wt (square (n+1))) h (chain (n+1) h) := by
  induction h with
  | zero => exact .nil
  | succ h ih => exact .cons rfl ih

theorem enough (n h : Nat) : h ≤ score (chain n h) := by
  unfold score
  cases n with
  | zero => rw [leafChain,(rightCost h).2]; omega
  | succ n => rw [heightChain (weighted n h)]; omega

inductive Entry
  | tree : Nat → Entry
  | line : Nat → Nat → Entry

def block : Entry → Block
  | .tree n => square n
  | .line n h => chain n h

def meets : List Entry → Bool
  | [] => false
  | .tree _::xs => meets xs
  | .line _ h::xs => decide (xs.length+2 ≤ h) || meets xs

theorem lower (xs : List Entry) (h : occurs rho (xs.map block)) : meets xs := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [List.map_cons,occurs,Bool.or_eq_true,decide_eq_true_eq,List.length_map] at h
    cases x with
    | tree n =>
      have := one n
      rw [block] at h
      exact ih (h.resolve_left (by omega))
    | line n m =>
      rw [meets,Bool.or_eq_true,decide_eq_true_eq]
      have := small n m
      rw [block] at h
      exact h.imp (by intro _;omega) ih

theorem upper (xs : List Entry) (h : meets xs) : occurs score (xs.map block) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    rw [List.map_cons,occurs,Bool.or_eq_true,decide_eq_true_eq,List.length_map]
    cases x with
    | tree n => exact .inr (ih h)
    | line n m =>
      rw [meets,Bool.or_eq_true,decide_eq_true_eq] at h
      exact h.imp (fun u => Nat.le_trans u (enough n m)) ih

theorem sharp (xs : List Entry) : Complete (basis (rule (xs.map block))) ↔ meets xs :=
  ⟨fun h => lower xs (necessary h),fun h => SingleInnerDecision.sufficient (upper xs h)⟩

theorem empty : ¬ Complete (basis (rule [])) := fun h => by
  have v := (sharp []).mp h
  contradiction

/-- The old δ and parity requirements both hold. -/
theorem witness : SingleInnerDecision.test [square 2] = none ∧
    SinglePath.aligned false (rule [square 2]) = false ∧
    test (rule [square 2]) ∧ ¬ Complete (basis (rule [square 2])) :=
  ⟨by decide, by decide, by decide, exclude (by decide)⟩

def verdict (l : List Block) : Option Bool :=
  if occurs score l then some true else
    if occurs rho l && !test (rule l) then none else some false

theorem yes (h : verdict Q = some true) : Complete (basis (rule Q)) := by
  unfold verdict at h
  split at h
  · exact SingleInnerDecision.sufficient ‹_›
  split at h <;> contradiction

theorem no (h : verdict Q = some false) : ¬ Complete (basis (rule Q)) := by
  intro c
  have nt : test (rule Q) = false := Bool.eq_false_iff.mpr (fun e => exclude e c)
  unfold verdict at h
  rw [necessary c,nt] at h
  split at h <;> contradiction

end FrontierResearch.SingleShadowDecision
