import FrontierResearch.SingleArbitrary1215Writer

/-! Q004. The Turing machine only has to halt with the correct Boolean
on inputs meeting the promise. Outside that domain it is unrestricted. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open Turing (TM Correct)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

/-- Two distinct slots occur once each. The third slot may occur
any number of times, including zero and one. -/
def twoSingletons (d : Body 3) : Prop :=
  ∃ i j, i ≠ j ∧ hits i d = 1 ∧ hits j d = 1

theorem noFamilyDecider (M : TM n a) (ok : ∀ v, Correct M (input v)) : False :=
  TriadWriter.no_machine input writer separates M ok

/-- A smaller promise already suffices. Only the middle argument repeats. -/
theorem middleUndecidable (M : TM n a)
    (ok : ∀ d : Body 3, hits fst d = 1 → hits thd d = 1 → 2 ≤ hits snd d →
      Correct M [⟨3,d⟩,K]) : False :=
  noFamilyDecider M (fun v => ok (body v) (promised v).1 (promised v).2.1 (promised v).2.2)

/-- No total correct decision procedure on the domain of Q004. -/
theorem undecidable (M : TM n a)
    (ok : ∀ d : Body 3, twoSingletons d → Correct M [⟨3,d⟩,K]) : False :=
  middleUndecidable M (fun d h v _ => ok d ⟨fst,thd,by decide,h,v⟩)

end FrontierResearch.SingleArbitrary1215
