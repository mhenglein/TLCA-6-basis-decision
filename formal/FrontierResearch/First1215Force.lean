import FrontierResearch.First1215Beta

/-! No property of the machine code, or of other possible assignments,
is assumed when recovering this exact closed program. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open SingleArbitrary1215 (Returns)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

theorem forcedByReturn (h : Returns (body m)) :
    Conv (test T.ap k (ruleTerm m 2) m) k := by
  obtain ⟨a,t,z,v,w,p⟩ := readback h
  have a₀ := rawMap (body m) a t z
  have e : Steps (SingleTrace.interp (body m) (SingleTrace.run a t z (pRow m)))
      (program T.ap k (ruleTerm m 2) m) :=
    a₀.program (k := kRow) (g := gRow) (rawPath v) (rawPath w) m
  have q := e.trans (pickU (acts m 2) _ _)
  exact (Cancel.steps_conv q).symm.trans (Cancel.steps_conv (rawPath p))

theorem forced (h : Complete (input m)) :
    Conv (test T.ap k (ruleTerm m 2) m) k :=
  forcedByReturn (SingleTrace.identity h)

end FrontierResearch.First1215
