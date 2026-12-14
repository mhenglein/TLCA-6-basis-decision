import FrontierResearch.SingleSeen

/-! Contract a stored term back to a fresh name until its first activation. No length can be added by contraction. -/
namespace FrontierResearch.SingleFreeze
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleSeen (Seen)

def put (q : Raw) : Raw → Raw
  | .name none => q
  | .name (some _) => F
  | .k => .k
  | .u => .u
  | a ⋄ b => put q a ⋄ put q b

theorem body (q a b z : Raw) (c : Row) : put q (run a b z c) =
    run (put q a) (put q b) (put q z) c := by
  induction c with
  | leaf i => match i with
    | none | some none | some (some none) => rfl
  | fork _ _ j h => rw [run,run,put,j,h]

theorem step (q : Raw) (h : Step c p r) : Step c (put q p) (put q r) := by
  induction h with
  | k => exact .k
  | u => rw [body]; exact .u
  | left _ ih => exact .left ih

theorem plain (q : Raw) (h : old p) : put q p = p := by
  induction p with
  | k | u => rfl
  | name v =>
    match v with
    | none => exact (h rfl).elim
    | some none => rfl
  | ap _ _ ih ig => rw [put,ih h.1,ig h.2]

theorem stackEq (q p : Raw) (a : Every old l) : put q (stack p l) = stack (put q p) l := by
  induction l generalizing p with
  | nil => rfl
  | cons x t ih => rw [stack,ih _ (pop a).2,put,plain q (pop a).1,stack]

theorem replace (q : Raw) (ha : old a) (v : Every old l) :
    put q (stack (a ⋄ X) l) = stack (a ⋄ q) l := by
  rw [stackEq q _ v,put,plain q ha]
  rfl

theorem leftover (q : Raw) (h : Partial p) : Partial (put q p) := by
  cases h with
  | k => exact .k
  | k1 => exact .k1
  | u => exact .u
  | u1 => exact .u1
  | u2 => exact .u2

theorem fixed (q : Raw) (i : V 2) (a : i ≠ none) (h : Neutral i p j) :
    Neutral i (put q p) j := by
  induction h with
  | base =>
    match i with
    | none => contradiction
    | some none => exact .base
  | arg _ ih => exact .arg ih

theorem top (h : Neutral i p j) (e : i = none) : startsX p := by
  induction h with
  | base => exact e
  | arg _ ih => exact ih

theorem falseHead (h : Neutral i p j) (e : startsX p) : i = none := by
  induction h with
  | base => exact e
  | arg _ ih => exact ih e

theorem freeze (s : Seen c (put q p) n) : ∃ i, i ≤ n ∧ Seen c p i := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    rcases classify c p with ⟨v,j,h⟩|⟨r,h⟩|h
    · cases v with
      | none => exact ⟨0,Nat.zero_le _,.done (top h rfl)⟩
      | some v =>
        have z := fixed q _ (by intro t; cases t) h
        cases falseHead z (SingleSeen.neutral z s)
    · obtain ⟨i,rfl,w⟩ := SingleSeen.remove (step q h) s
      obtain ⟨u,b,t⟩ := ih i (Nat.lt_succ_self _) w
      exact ⟨_,Nat.succ_le_succ b,.more h t⟩
    · exact (SingleSeen.blocked (leftover q h) s).elim

theorem shorter {q : Raw} (s : Seen c (stack (p ⋄ q) l) n) (a : old p) (v : Every old l) :
    ∃ i, i ≤ n ∧ Seen c (stack (p ⋄ X) l) i := by
  rw [← replace q a v] at s
  exact freeze s

end FrontierResearch.SingleFreeze
