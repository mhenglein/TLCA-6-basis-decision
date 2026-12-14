import FrontierResearch.SingleOrbitBase

/-! A staged projection using only the first return equation at the final state. -/
namespace FrontierResearch.SingleOrbitStages
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleMachine (Eqv arg)
local notation "K" => Raw.k
local notation "U" => Raw.u
open SingleShape (Block dot)
open SingleStaged (pad value)
open LastBlock (basis last)
open SingleTail (Form row)
variable {c : Row} {r : Block} {p q x y z t a b s : Raw} {n i j : Nat}
open SingleOrbitBase

def G (k : Kit c r) := k.W K (K ⋄ K)

def seq (k : Kit c r) (H : Raw) : List Raw → Raw
  | [] => H
  | f::l => k.W f (k.W (seq k H l) (G k))

def program (k : Kit c r) (H L : Raw) (l : List Raw) := k.W (seq k H l) L

theorem give (k : Kit c r) (v : Eqv c (eval r s) (K ⋄ s)) :
    Eqv c (G k ⋄ s ⋄ p ⋄ q) s := by
  have a := (k.fire K (K ⋄ K) s).trans
    (plug (applyK _ _ _) v)
  exact strip (strip a p) q

theorem runSeq (k : Kit c r) (H z : Raw) (l : List Raw)
    (v : Eqv c (eval r s) (K ⋄ s)) (hv : Eqv c (value H l z) s) :
    Eqv c (seq k H l ⋄ z) s := by
  induction l generalizing z with
  | nil => exact hv
  | cons f l ih =>
    rw [seq]
    apply (k.fire _ _ _).trans
    apply (left (k.fire _ _ _) _).trans
    apply (left (left (arg (G k) (ih _ hv)) _) _).trans
    exact give k v

theorem complete (d : Form) (ok : SingleCopy.allowed d) (size : d.rest = [])
    (k : Kit (row d) r) (H L : Raw) (l : List Raw)
    (o : SingleMachine.pure (program k H L l))
    (cond : Holds r) (hv : Eqv (row d) (value H l F) s)
    (v : Eqv (row d) (s ⋄ s) (K ⋄ s))
    (w : Eqv (row d) (L ⋄ s ⋄ eval r F ⋄ X ⋄ X) F) :
    Complete (basis (row d)) := by
  apply (SingleCriterion.trace d).mpr
  rw [size]
  refine ⟨ok,program k H L l,SingleMachine.closed o,?_⟩
  have u := (k.fire (seq k H l) L F).trans
    (left (arg L (runSeq k H F l (cond v) hv)) (eval r F))
  exact bare ((left (left u X) X).trans w)

end FrontierResearch.SingleOrbitStages
