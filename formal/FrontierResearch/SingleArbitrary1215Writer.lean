import FrontierResearch.SingleArbitrary1215Separate
import FrontierResearch.TriadWriter

/-! A binary writer in SK for this family, with one program occurrence
in the protecting context. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open Diagonal (Eqv)
open Binary (Word Prints variableWord rules write)
open Bracket Bracket.E
open Quotation (Good constant fold recursor)

def emit (p : Bool → CL) (d : Row) := write p (Binary.body variableWord d)

def combine (p : Bool → CL) : E 2 :=
  star (Binary.pairExpr p) (.lit (emit p kRow)) (.lit (emit p gRow)) (v 1) (v 0)

theorem combineEq (p : Bool → CL) (a b : Row) :
    Eqv (.ap (.ap (fn2 (combine p)) (emit p a)) (emit p b))
      (emit p (star Body.fork kRow gRow a b)) := by
  let σ := push (emit p b) (push (emit p a) empty)
  have r : Compatible (@Body.fork 3) (Binary.pairExpr p)
      (fun d e => run σ e = emit p d) := by
    constructor
    intro x y s t u w
    change CL.ap _ (CL.ap (CL.ap _ (run σ y)) (run σ t)) = _
    rw [u,w]
    rfl
  have e := r.star (k := kRow) (g := gRow) (a := a) (b := b)
    (K := .lit (emit p kRow)) (G := .lit (emit p gRow)) (A := v 1) (B := v 0)
    rfl rfl rfl rfl
  exact (beta2 (combine p) (emit p a) (emit p b)).trans (e ▸ Eqv.refl _)

abbrev part (m : CL) := code Body.fork kRow gRow m

theorem emitFold (p : Bool → CL) (m : CL) :
    Eqv (fold (emit p (part .k)) (emit p (part .s)) (fn2 (combine p)) m)
      (emit p (part m)) := by
  induction m with
  | k | s => exact .refl _
  | ap f x a b =>
    exact (Eqv.ap (.ap (.refl _) a) b).trans (combineEq p (part f) (part x))

abbrev WriteRow (p : Bool → CL) (f : CL → Row) := Good (fun m => emit p (f m))

theorem writePart (p : Bool → CL) : WriteRow p part := by
  obtain ⟨v,h⟩ := recursor (constant (emit p (part .k))) (constant (emit p (part .s)))
    (constant (fn2 (combine p)))
  exact ⟨v,fun m => (h m).trans (emitFold p m)⟩

def liftFork (a b : CL → Row) (m : CL) : Row := .fork (a m) (b m)
def fixedRow (a : Row) (_ : CL) := a

theorem writeMap (p : Bool → CL) : Compatible liftFork unitOp (fun r _ => WriteRow p r) := by
  constructor
  intro a b c d h g
  exact Prints.join (p := p) (f := fun m => Binary.body variableWord (a m))
    (g := fun m => Binary.body variableWord (c m)) h g

theorem writeBody (p : Bool → CL) : WriteRow p body := by
  let r := writeMap p
  have ct (a : Row) : WriteRow p (fixedRow a) := constant (emit p a)
  have l := r.star (K := ()) (G := ()) (A := ()) (B := ())
    (ct kRow) (ct gRow) (writePart p) (ct (part .k))
  have v := r.star (K := ()) (G := ()) (A := ()) (B := ()) (ct kRow) (ct gRow) l (ct kRow)
  have a := r.pick (K := ()) (G := ()) (A := ()) (B := ()) (ct kRow) (ct gRow) v (ct kRow)
  have w := r.inner (K := ()) (G := ()) (A := ()) (D := ()) (X := ()) (ct kRow) (ct gRow) (ct dRow) a (ct hole)
  have j := r.middle (K := ()) (G := ()) (A := ()) (T := ()) (ct kRow) (ct gRow) (ct gr) w
  have ap {a b} (s : WriteRow p a) (t : WriteRow p b) := r.ap (b := ()) (d := ()) s t
  exact ap (ap (ap (ap (ap (ct gr) j) (ct gr))
    (ct (instruction Body.fork gr))) (ct kr)) (ct (field Body.fork gr))

theorem writer (p : Bool → CL) : Prints p (fun m => rules (input m)) := by
  have v : Prints p (fun m => Binary.body variableWord (body m)) := writeBody p
  exact ((Binary.fixed (Binary.unary 3)).cat v).join (Binary.fixed (rules [K]))

end FrontierResearch.SingleArbitrary1215
