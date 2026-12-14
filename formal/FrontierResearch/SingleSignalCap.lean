import FrontierResearch.SingleSignalPath

/-! Truncate all command paddings at four times the leaf count. -/
namespace FrontierResearch.SingleSignalCap
open SingleTrace SingleStack
open TriadRows (Row)

open SingleMachine (Eqv arg pure)
open SingleOrbitBase (eval read step plug left strip applyK)
open SingleStaged (pad)
open SingleShadowSquare (square)
open SingleShape (Block dot)
local notation "K" => Raw.k
local notation "U" => Raw.u
open SingleBeaconBase

open SingleSignalCode
open SingleSignalEval
open SingleSignalTest (test)
variable {a b c d : Tag} {r : Block} {i j k n m : Nat} {f g : Code}
open SingleSignalSize SingleSignalPath
open SingleLeaf (size)

def cut (n : Nat) : Cmd → Cmd
  | .give m up => .give (min m n) up
  | .use up => .use up

def cap (n : Nat) (f : Code) : Code := fun j => cut (4*n) (f j)

/-- Far enough below the cap, two different paddings cannot yet be observed. -/
inductive Same (k : Nat) : Tag → Tag → Prop
  | eq (a : Tag) : Same k a a
  | high {m n : Nat} {u v : Bool} (l : k ≤ m) (w : k ≤ n) :
      Same k (.padded m u) (.padded n v)

theorem lower (a : Same n b c) (h : m ≤ n) : Same m b c := by
  cases a with
  | eq => exact .eq _
  | high l w => exact .high (Nat.le_trans h l) (Nat.le_trans h w)

theorem reply (h : i ≤ n) (j : Nat) (c : Cmd) :
    Same n (response i j c) (response i j (cut (4*n) c)) := by
  cases c with
  | use => exact .eq _
  | give m up =>
    rw [cut]
    by_cases l : m ≤ 4*n
    · rw [Nat.min_eq_left l]; exact .eq _
    rw [Nat.min_eq_right (by omega),response,response,
      if_pos (show 3*i ≤ m by omega),if_pos (show 3*i ≤ 4*n by omega)]
    exact .high (by omega) (by omega)

theorem original (h : index a ≤ n) (b : Tag) (f : Code) :
    Same n (combine f a b) (combine (cap n f) a b) := by
  cases a with
  | value i =>
    cases b with
    | value j =>
      rw [combine,combine]
      split
      · exact reply h j _
      exact .eq _
    | _ => exact .eq _
  | padded m u =>
    cases m with
    | zero => cases u <;> cases b <;> exact .eq _
    | succ => exact .eq _
  | _ => exact .eq _

theorem next (ha : Same (k+1) a b) (hc : Same (k+1) c d)
    (h : index a ≤ n) (l : k ≤ n) (f : Code) :
    Same k (combine f a c) (combine (cap n f) b d) := by
  cases ha with
  | @high m j u v x y =>
    cases m with
    | zero => exfalso;omega
    | succ m =>
      cases j with
      | zero => exfalso;omega
      | succ j => exact .high (by omega) (by omega)
  | eq a =>
    cases hc with
    | eq => exact lower (original h _ _) l
    | high x y =>
      cases a with
      | padded i u =>
        cases i with
        | zero =>
          cases u with
          | true => exact .eq _
          | false => exact .high (by omega) (by omega)
        | succ => exact .eq _
      | _ => exact .eq _

theorem below (f : Code) (h : size r ≤ n) :
    Same (n+1-size r) (compute f r) (compute (cap n f) r) := by
  induction r with
  | leaf => exact .eq _
  | fork x y l w =>
    have p := pos x
    have v := pos y
    rw [size] at h
    rw [compute,compute,size]
    exact next (lower (l (by omega)) (by omega)) (lower (w (by omega)) (by omega))
      (by have := small f x; omega) (by omega) f

theorem preserve (r : Block) (f : Code) : test r f = test r (cap (size r) f) := by
  suffices accepts r f = accepts r (cap (size r) f) by
    unfold test; rw [this]
  unfold accepts
  generalize hx : compute f r = x
  generalize hy : compute (cap (size r) f) r = y
  have e := below f (Nat.le_refl (size r))
  rw [hx,hy] at e
  cases e <;> rfl

end FrontierResearch.SingleSignalCap
