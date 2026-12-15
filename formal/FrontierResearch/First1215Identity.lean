import FrontierResearch.First1215Separate
import FrontierResearch.SingleArbitrary1215Identity

/-! Identity alone already characterizes all members of the constructed
family. Some other pairs represent identity without being bases. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open SingleTrace T
variable {m : CL} {c : Row}

open SingleArbitrary1215 (Returns idTerm returnsOfIdentity)

theorem testSub (σ : V i → T j) :
    sub σ (test T.ap k (ruleTerm m i) m) = test T.ap k (ruleTerm m j) m := by
  have r : Compatible (@T.ap i) (@T.ap j) (fun a b => sub σ a = b) := by
    constructor
    intro x y s t v w
    rw [sub,v,w]
  have h : sub σ (ruleTerm m i) = ruleTerm m j := by
    refine (Parallel.sub_sub (m := 0) (Rule.term ⟨3,body m⟩) Empty.elim σ).trans ?_
    exact congrArg (fun f : V 0 → T j => sub f (Rule.term ⟨3,body m⟩))
      (funext (fun e => Empty.elim e))
  exact r.test (k := k) (K := k) rfl h m

/-- The test is closed. Its characterization holds also at context size zero. -/
theorem testIff (m : CL) (i : Nat) :
    Conv (test T.ap k (ruleTerm m i) m) k ↔ Complete (input m) := by
  constructor
  · intro h
    have v := Cancel.conv_substitute h (fun _ => (k : T 3))
    rw [testSub] at v
    exact sufficesTest v
  · intro h
    have v := Cancel.conv_substitute (forced h) (fun _ => (k : T i))
    rw [testSub] at v
    exact v

theorem completeOfReturn (h : Returns (body m)) : Complete (input m) :=
  (testIff m 2).mp (forcedByReturn h)

theorem returnsIff (m : CL) : Returns (body m) ↔ Complete (input m) :=
  ⟨completeOfReturn, SingleTrace.identity⟩

theorem identityIff (m : CL) : Represents (input m) idTerm ↔ Complete (input m) :=
  ⟨fun h => completeOfReturn (returnsOfIdentity h), fun h => h idTerm⟩

end FrontierResearch.First1215
