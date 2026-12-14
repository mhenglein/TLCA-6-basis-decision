import FrontierResearch.SingleSignalForced
import FrontierResearch.SingleSignalPerfect

/-! A linear lower bound on the padding cap for this search. -/
namespace FrontierResearch.SingleSignalLinear
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleBeaconBase

open SingleShape (Block dot)
open SingleSignalCode
open SingleSignalEval
open SingleSignalTest (test)
open SingleSignalPath (sharp need)
open SingleSignalSearch (bounded exactSearch search)
open SingleSignalCap (cut cap preserve)
open LastBlock (basis)
open SingleLeaf (size)
open SingleInnerPath (delta)
open SingleInnerDecision (right)
variable {r : Block} {f : Code}
open SingleSignalDecision (check exactCheck)
open SingleSignalWeight (weight)
variable {n m j : Nat} {a b : Tag}
open SingleSignalExamples (P zz Z base family feed program onP start fits guard)

open SingleSignalForced (last lower)

def drain (f : Code) : Nat → Tag → Tag
  | 0, t => t
  | n+1, t => drain f n (combine f t .unknown)

def sample (n : Nat) := family (List.replicate n Z)

theorem transfer (h : compute f Z = .unknown) (r : Block) (n : Nat) :
    compute f (feed r (List.replicate n Z)) = drain f n (compute f r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,feed,ih,compute,h,drain]

theorem pull (e : combine f a .unknown = .padded n false) :
    a = .padded (n+1) false := by
  cases a with
  | padded m u =>
    cases m with
    | zero => cases u <;> contradiction
    | succ m =>
      change Tag.padded m u = .padded n false at e
      cases e; rfl
  | _ => contradiction

theorem two (h : combine f (drain f 2 a) (.value 6) = .guard 6) :
    a = .padded 2 false := by
  cases a with
  | padded m u =>
    match m with
    | 0 | 1 => cases u <;> contradiction
    | 2 => cases u <;> first | rfl | contradiction
    | _+3 => contradiction
  | _ => contradiction

theorem force (b : 2 ≤ n) (h : combine f (drain f n a) (.value 6) = .guard 6) :
    a = .padded n false := by
  induction n generalizing a with
  | zero => exfalso; omega
  | succ n ih =>
    by_cases e : n=1
    · subst n; exact two h
    exact pull (f := f) (ih (by omega) h)

theorem command {c : Cmd} (e : response 1 6 c = .padded n false) :
    c = .give (n+3) false := by
  cases c with
  | use => contradiction
  | give m b =>
    rw [response] at e
    split at e
    · cases e; rw [show m-3*1+3=m by omega]
    split at e
    · cases b <;> contradiction
    split at e <;> contradiction

theorem required (b : 2 ≤ n) (h : test (sample n) f) : f 6 = .give (n+3) false := by
  simp only [test,Bool.and_eq_true] at h
  have w := guard h.2
  rw [sample,family,compute] at w
  have p := last w
  obtain ⟨g,l⟩ := lower p
  rw [p,transfer l,SingleSignalExamples.base,compute,g,p] at w
  exact command (force b w)

theorem threshold (b : 2 ≤ n) : search (sample n) m ↔ n+3 ≤ m := by
  rw [exactSearch]
  constructor
  · rintro ⟨f,w,v⟩
    have a := w 6
    rw [required b v] at a
    exact a
  intro e
  refine ⟨program (List.replicate n Z).length,?_,SingleSignalExamples.pass _⟩
  intro j
  rw [program,List.length_replicate]
  split
  · trivial
  exact e

theorem length (n : Nat) : size (sample n) = 4*n+16 := by
  have aux (r : Block) (m : Nat) : size (feed r (List.replicate m Z)) = size r + 4*m := by
    induction m generalizing r with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,feed,ih,size,show size Z=4 by rfl]
      omega
  rw [sample,family,size,aux,show size SingleSignalExamples.base=9 by rfl,show size P=7 by rfl]
  omega

theorem possible (n : Nat) : check (sample n) :=
  (exactCheck _).mpr ⟨_,SingleSignalExamples.pass _⟩

end FrontierResearch.SingleSignalLinear
