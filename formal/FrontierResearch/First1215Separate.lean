import FrontierResearch.First1215Compose
import FrontierResearch.First1215Negative

/-! Recover the two open witnesses from the same successful test. The
imported criterion closes actual trees, including their last binder. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

open SingleWire (Old old_ap old_k old_u)
open Diagonal (Eqv numeral)

variable {c : Row} {v w : T 3}

theorem oldPad (i : Nat) (a : Old c v) : Old c (pad T.ap k i v) := by
  induction i with
  | zero => exact a
  | succ _ ih => exact old_ap (old_k _) ih

theorem oldMake (a : Old (body m) v) (b : Old (body m) w) :
    Old (body m) (make T.ap k (ruleTerm m 3) v w) :=
  old_ap (old_ap (old_u _) a) (oldPad 2 (old_ap (old_u _) (oldPad 2 b)))

theorem oldPair (a : Old (body m) v) (b : Old (body m) w) :
    Old (body m) (record2 (ruleTerm m 3) v w) :=
  oldMake (oldMake (old_k _) b) a

theorem oldCompose (a : Old (body m) v) (b : Old (body m) w) :
    Old (body m) (compose (ruleTerm m 3) v w) :=
  old_ap (old_ap (old_u _) (oldPair (oldPair a b) (oldPad 7 (old_u _)))) (oldPad 2 (old_k _))

theorem precompose (h : Conv (test T.ap k (ruleTerm m 3) m) k)
    (a : Old (body m) v) (i : Nat) :
    ∃ p, Old (body m) p ∧ ∀ x, Conv (p ⬝ x) (v ⬝ pad T.ap k i x) := by
  induction i with
  | zero => exact ⟨v,a,fun _ => .refl _⟩
  | succ i ih =>
    obtain ⟨p,u,law⟩ := ih
    refine ⟨_,oldCompose u (old_k _),fun x => ?_⟩
    have e : pad T.ap k i (k ⬝ x) = pad T.ap k (i+1) x := by
      clear law
      induction i with
      | zero => rfl
      | succ i ih => exact congrArg (T.ap k) ih
    rw [← e]
    exact (composeLaw (acts m 3) h p k x).trans (law _)

theorem sufficesTest (h : Conv (test T.ap k (ruleTerm m 3) m) k) : Complete (input m) := by
  have f : Old (body m) Cancel.f := ⟨var (n := 2) none,.name _,rfl⟩
  have r : Old (body m) Cancel.g := ⟨var (n := 2) (some none),.name _,rfl⟩
  apply (SingleUniform.two_tests (body m)).mpr
  constructor
  · obtain ⟨_,⟨p,u,rfl⟩,law⟩ := precompose h (oldPair (old_k _) f) 8
    exact ⟨p,u,(law Cancel.x).trans (Cancel.steps_conv (lastField (acts m 3) k _ _))⟩
  · obtain ⟨p,u,e⟩ := oldCompose f r
    refine ⟨p,u,?_⟩
    rw [e]
    exact composeLaw (acts m 3) h _ _ _

theorem zero (e : Eqv m (numeral 0)) : Complete (input m) :=
  sufficesTest (success (acts m 3) e)

theorem positive : Complete (input (numeral 0)) := zero (.refl _)

theorem separates : Diagonal.Separates (fun v => Complete (input v)) := ⟨zero,one⟩

end FrontierResearch.First1215
