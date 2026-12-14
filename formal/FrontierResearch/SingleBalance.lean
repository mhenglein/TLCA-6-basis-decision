import FrontierResearch.SingleWord

/-! Each L costs at most one operand and each D supplies one. The balance of every prefix must be nonnegative for this estimate. -/
namespace FrontierResearch.SingleBalance
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord SingleYield SingleStation
open SingleShape (Block dot)
open LastBlock (basis)

inductive Balanced : Word → Nat → Prop
  | start : Balanced .start 1
  | L : Balanced w d → Balanced (.L w) (d+1)
  | D : Balanced w (d+1) → Balanced (.D w) d

def score : Word → Option Nat
  | .start => some 1
  | .L w => (score w).map Nat.succ
  | .D w => match score w with
    | some (d+1) => some d
    | _ => none

theorem read (v : Balanced w d) : score w = some d := by
  induction v with
  | start => rfl
  | L _ ih | D _ ih => rw [score,ih] <;> rfl

theorem sound (h : score w = some d) : Balanced w d := by
  induction w generalizing d with
  | start => cases h;exact .start
  | L w ih =>
    rw [score] at h
    cases e : score w with
    | none => rw [e] at h; contradiction
    | some j => rw [e] at h; cases h; exact .L (ih e)
  | D w ih =>
    rw [score] at h
    split at h
    next j e => cases h; exact .D (ih e)
    next => contradiction

theorem flow (v : Balanced w d) (h : Good c a) (z : Raw) (l : List Raw)
    (b : d+1 ≤ l.length) : Arrive c (stack (form a z w) l) z (l.length-d) := by
  induction v generalizing l with
  | start => exact applyGood h _ _ b
  | @L w d _ ih =>
    obtain ⟨t,u,f⟩ := applyGood h (form a z w) l (by omega)
    exact early f (lower (ih t (by omega)) (by omega))
  | @D w d _ ih =>
    exact lower (ih (a :: l) (by rw [List.length_cons]; omega)) (by rw [List.length_cons];omega)

def Hot (c : Row) (p z : Raw) := ∀ l : List Raw, 2 ≤ l.length → Arrive c (stack p l) z 1

theorem exclude (ps ts : List Block) (h : Balanced w d) (e : d ≤ ts.length+1)
    (u : ∀ a, Path (rule ps w ts) a .u → ∀ z, Hot (rule ps w ts) (form a z w) z) :
    ¬ Complete (basis (rule ps w ts)) := by
  apply SingleNetwork.blocked (net ps w ts)
  intro a v z l m
  change ts.length+2 ≤ l.length at m
  rcases v with g | g
  · exact lower (flow h g z l (by omega)) (by omega)
  · exact u a g z l (by omega)

end FrontierResearch.SingleBalance
