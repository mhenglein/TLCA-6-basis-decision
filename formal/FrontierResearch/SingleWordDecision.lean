import FrontierResearch.SingleWordProgram
import FrontierResearch.SinglePowers

/-! Decision for a literal word with at least two leading copies. The total balance is compared to zero, independently of the number of trailing copies. -/
namespace FrontierResearch.SingleWordDecision
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word write fold)
open SingleBalance (score)
open SingleHot (power)
open SingleWordLoad (finish)
open SingleShape (dot)
open SingleSolitary (Ending)
open SingleIterate (next)
open TriadRows (Row kr gr hole)
open LastBlock (basis)

def prior : Word → Bool
  | .start => true
  | .L w => prior w
  | .D (.D _) => true
  | .D _ => false

def allowedEnd : Word → Bool
  | .start => true
  | .L w => prior w
  | .D _ => false

def accepts (w : Word) : Bool :=
  match score w with
  | some (_+1) => allowedEnd w
  | _ => false

theorem accepts_iff (w : Word) :
    accepts w ↔ allowedEnd w ∧ ∃ i, score w = some (i+1) := by
  unfold accepts
  cases e : score w with
  | none =>
    constructor
    · intro h;contradiction
    · rintro ⟨_,_,h⟩;cases h
  | some i =>
    cases i with
    | zero =>
      constructor
      · intro h;contradiction
      · rintro ⟨_,_,h⟩;cases h
    | succ i => exact ⟨fun h => ⟨h,i,rfl⟩,fun h => h.1⟩

theorem initial (i : Nat) : allowedEnd (power i) ∧ prior (power i) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ _ ih => exact ⟨ih.2,ih.2⟩

theorem multiple (w : Word) (j : Nat) :
    allowedEnd (finish w (j+1)) ∧ prior (finish w (j+1)) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ _ ih => exact ⟨ih.2,ih.2⟩

theorem single (h : Ending w) : allowedEnd w = false ∧ prior w = false := by
  induction h with
  | first | later => exact ⟨rfl,rfl⟩
  | more _ ih => exact ⟨ih.2,ih.2⟩

theorem shapes (w : Word) :
    (∃ i, w = power i) ∨ (∃ u, w = .D u) ∨ Ending w ∨ ∃ u j, w = finish u (j+1) := by
  induction w with
  | start => exact .inl ⟨0,rfl⟩
  | D w _ => exact .inr (.inl ⟨w,rfl⟩)
  | L w ih =>
    rcases ih with ⟨i,rfl⟩ | ⟨u,rfl⟩ | h | ⟨u,j,rfl⟩
    · exact .inl ⟨i+1,rfl⟩
    · cases u with
      | start => exact .inr (.inr (.inl .first))
      | L => exact .inr (.inr (.inl .later))
      | D w => exact .inr (.inr (.inr ⟨w,0,rfl⟩))
    · exact .inr (.inr (.inl (.more h)))
    · exact .inr (.inr (.inr ⟨u,j+1,rfl⟩))

theorem concat (p : Row) (l r : List SingleShape.Block) :
    write p (l ++ r) = write (write p l) r := by
  induction l generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem writeBack (p : Row) (m : Nat) :
    write p (List.replicate m dot) = next p kr Body.fork m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ',concat]
    rw [next,← ih]
    rfl

theorem pure (j : Nat) :
    fold Body.fork kr hole (power j) = SinglePower.times Body.fork kr hole (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [power,fold,ih];rfl

theorem same (m r j : Nat) :
    row ⟨m,r,power j⟩ = SingleMany.rule m (j+1) r := by
  unfold row SingleWord.rule
  dsimp only
  rw [writeBack,writeBack,pure]
  induction r with
  | zero => rfl
  | succ r ih => rw [next,SingleMany.rule,ih]

theorem decision (m r : Nat) (w : Word) :
    Complete (basis (row ⟨m+2,r,w⟩)) ↔ accepts w := by
  rw [accepts_iff]
  constructor
  · intro h
    refine ⟨?_,SingleWordTest.necessary h⟩
    rcases shapes w with ⟨j,rfl⟩ | ⟨u,rfl⟩ | q | ⟨u,j,rfl⟩
    · exact (initial j).1
    · exact (SingleEnding.last dot dot (List.replicate m dot) u (List.replicate r dot) h).elim
    · exact (SingleSolitary.excluded m r q h).elim
    · exact (multiple u j).1
  · rintro ⟨h,i,e⟩
    rcases shapes w with ⟨j,rfl⟩ | ⟨u,rfl⟩ | q | ⟨u,j,rfl⟩
    · rw [same]
      exact (SinglePowers.classify _ _ _).mpr (by omega)
    · contradiction
    · rw [(single q).1] at h;contradiction
    · exact SingleWordProgram.multiple (s := ⟨m+2,r,finish u (j+1)⟩)
        (show 2 ≤ m+2 by omega) rfl e

end FrontierResearch.SingleWordDecision
