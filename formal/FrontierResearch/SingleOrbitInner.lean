import FrontierResearch.SingleOrbitSides

/-! One inner slot. The appender uses the left spine length of the terminal block. -/
namespace FrontierResearch.SingleOrbitInner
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

open SingleOrbitSides (inner fireC third)
open SingleFourWitness (short)
open SingleOrbitStages (program complete)
open SingleRetract (degrees)

def P (v : Raw) := U ⋄ pad 2 v
def A := pad 8 K
def B := pad 4 K
def C := pad 3 K

def arms (i : Nat) := short (P A) (short (P (pad i B)) (P (pad i C)))

theorem emit (r : Block) (v z q : Raw) :
    Eqv (row (inner r)) (P v ⋄ z ⋄ q) (z ⋄ v ⋄ eval r q) := by
  apply (fireC r (pad 2 v) z q).trans
  exact left (arg z (SingleMachine.check _ 6 _ _ (by rfl))) _

def extra (r : Block) (x : Raw) := eval r (eval r (P A ⋄ x))

theorem three (r : Block) (x : Raw) :
    Eqv (row (inner r)) (arms (degrees r) ⋄ x)
      (x ⋄ A ⋄ B ⋄ C ⋄ extra r x ⋄ eval r x) := by
  let b := pad (degrees r) B
  let d := pad (degrees r) C
  let k := third r
  let firstArg := P A ⋄ x
  let v := P b ⋄ firstArg
  apply (k.fire (P A) (short (P b) (P d)) x).trans
  apply (left (k.fire (P b) (P d) firstArg) _).trans
  apply (left (emit r d v (eval r firstArg)) _).trans
  apply (left (left (emit r b firstArg d) _) _).trans
  exact left (left (plug ((emit r A x b).trans (arg _ (erase r _ B))) (erase r _ C)) _) _

def mark (i : Nat) := short (arms i) (U ⋄ pad 6 F)
def state (i : Nat) := U ⋄ mark i ⋄ K
def tail (r : Block) (x : Raw) := pad 6 F ⋄ eval r x ⋄ eval r x

theorem seven (r : Block) (x : Raw) :
    Eqv (row (inner r)) (mark (degrees r) ⋄ x)
      (x ⋄ A ⋄ B ⋄ C ⋄ extra r x ⋄ eval r x ⋄ tail r x ⋄ eval r (eval r x)) := by
  apply ((third r).fire (arms (degrees r)) (U ⋄ pad 6 F) x).trans
  apply (fireC r _ _ _).trans
  exact left (left (three r x) _) _

theorem send (r : Block) (x : Raw) :
    Eqv (row (inner r)) (state (degrees r) ⋄ x)
      (mark (degrees r) ⋄ x ⋄ x) :=
  (fireC r _ _ _).trans (applyK _ _ _)

theorem pairTest (r : Block) :
    let t := mark (degrees r)
    Eqv (row (inner r)) (t ⋄ t) K := by
  apply (seven r (mark (degrees r))).trans
  apply (left (left (left (left (left (left (seven r A) _) _) _) _) _) _).trans
  exact SingleMachine.check _ 50 _ _ (by rfl)

theorem returnTest (r : Block) :
    let s := state (degrees r)
    Eqv (row (inner r)) (s ⋄ s) (K ⋄ s) := by
  let s := state (degrees r)
  apply (send r s).trans
  apply (left (seven r s) _).trans
  have a := (send r A).trans (left (seven r A) _)
  apply (left (left (left (left (left (left (left a _) _) _) _) _) _) _).trans
  exact SingleMachine.check _ 50 _ _ (by rfl)

def H := U ⋄ K ⋄ U
def L := U ⋄ pad 7 K
def list (i : Nat) := List.replicate 6 K ++ [U,U ⋄ (K ⋄ arms i)]

theorem start (w : Sends r) :
    Eqv (row (inner r)) (value H (list (degrees r)) F) (state (degrees r)) :=
  (fireC r K U (mark (degrees r))).trans (plug (arg _ (applyK _ _ _)) (w (pairTest r)))

theorem purePad (i : Nat) (h : SingleMachine.pure t) : SingleMachine.pure (pad i t) := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih

theorem pureArms (i : Nat) : SingleMachine.pure (arms i) := by
  have b := purePad (t:=B) i rfl
  have d := purePad (t:=C) i rfl
  simp only [arms,short,P,show ∀ x, pad 2 x = K ⋄ (K ⋄ x) from fun _ => rfl,
    SingleMachine.pure,b,d,Bool.and_true,Bool.true_and]
  rfl

set_option maxRecDepth 4096 in
theorem innerYes (cond : Holds r) (d : Sends r) : Complete (basis (row (inner r))) := by
  apply complete (inner r) (.inl rfl) rfl (third r)
    H L (list (degrees r)) _ cond (start d) (returnTest r)
  · exact SingleMachine.check _ 90 _ _ (by rfl)
  have closed (q : Raw) (h : SingleMachine.pure q) :
      SingleMachine.pure (program (third r) H L
        (List.replicate 6 K ++ [U,U ⋄ (K ⋄ q)])) := by
    simp [program,SingleOrbitStages.seq,third,short,SingleOrbitStages.G,
      SingleMachine.pure,h,H,L,pad]
  exact closed _ (pureArms _)

theorem odd (n : Nat) :
    Complete (basis (row (inner (SingleShadowSquare.square (2*n+1))))) :=
  innerYes (SingleOrbitBase.odd n).1 (SingleOrbitBase.odd n).2

end FrontierResearch.SingleOrbitInner
