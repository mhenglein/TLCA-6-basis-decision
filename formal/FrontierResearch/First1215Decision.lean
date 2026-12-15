import FrontierResearch.First1215Writer

/-! Q004. The Turing machine only has to halt with the correct Boolean
on inputs meeting the promise. Outside that domain it is unrestricted. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open Turing (TM Correct)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

theorem noFamilyDecider (M : TM n a) (ok : ∀ v, Correct M (input v)) : False :=
  TriadWriter.no_machine input writer separates M ok

/-- No algorithm for the first-slot restriction, even requiring two copies. -/
theorem undecidable (M : TM n a)
    (ok : ∀ d : Body 3, 2 ≤ hits fst d → hits snd d = 1 → hits thd d = 1 →
      Correct M [⟨3,d⟩,K]) : False :=
  noFamilyDecider M (fun v => ok (body v) (promised v).1 (promised v).2.1 (promised v).2.2)

end FrontierResearch.First1215
