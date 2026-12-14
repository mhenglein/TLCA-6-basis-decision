import FrontierResearch.SingleOrbitStages

/-! One outer slot in either order, with the terminal block left symbolic. -/
namespace FrontierResearch.SingleOrbitSides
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

open SingleFourWitness (pair rev short stagesA A stagesB B handle)
open SingleOrbitStages (complete)

def front (r : Block) : Form := ⟨true,[dot],[],r,[]⟩
def back (r : Block) : Form := ⟨false,[dot],[],r,[]⟩
def inner (r : Block) : Form := ⟨true,[],[dot],r,[]⟩

theorem fireA (r : Block) (p q t : Raw) :
    Eqv (row (front r)) (U ⋄ p ⋄ q ⋄ t) (q ⋄ t ⋄ (p ⋄ t) ⋄ eval r t) := by
  rw [← read p q]
  exact SingleLive.equation .u

theorem fireB (r : Block) (p q t : Raw) :
    Eqv (row (back r)) (U ⋄ p ⋄ q ⋄ t) (p ⋄ t ⋄ (q ⋄ t) ⋄ eval r t) := by
  rw [← read p q]
  exact SingleLive.equation .u

theorem fireC (r : Block) (p q t : Raw) :
    Eqv (row (inner r)) (U ⋄ p ⋄ q ⋄ t) (q ⋄ (p ⋄ t ⋄ t) ⋄ eval r t) := by
  rw [← read p q]
  exact SingleLive.equation .u

def first (r : Block) : Kit (row (front r)) r :=
  ⟨pair,fun p q t => (fireA r p (K ⋄ q) t).trans (left (left (applyK _ _ _) _) _)⟩

def second (r : Block) : Kit (row (back r)) r :=
  ⟨rev,fun p q t => (fireB r (K ⋄ q) p t).trans (left (left (applyK _ _ _) _) _)⟩

def third (r : Block) : Kit (row (inner r)) r :=
  ⟨short,fun p q t => (fireC r (K ⋄ p) q t).trans (left (arg _ (left (applyK _ _ _) _)) _)⟩

set_option maxRecDepth 2048 in
theorem frontYes (cond : Holds r) : Complete (basis (row (front r))) := by
  apply complete (front r) (.inl rfl) rfl (first r) (U ⋄ K) (A (pad 5 K)) stagesA
    rfl cond (.refl _)
  · exact SingleMachine.check _ 98 _ _ (by rfl)
  exact SingleMachine.check _ 79 _ _ (by rfl)

def marker := (U ⋄ (U ⋄ B (pad 11 K) ⋄ (K ⋄ pad 4 K))) ⋄ pad 9 F
def state := U ⋄ (U ⋄ (K ⋄ (U ⋄ K ⋄ K)) ⋄ marker) ⋄ K

set_option maxRecDepth 4096 in
theorem backYes (cond : Holds r) (d : Sends r) :
    Complete (basis (row (back r))) := by
  have tt : Eqv (row (back r)) (marker ⋄ marker) K :=
    SingleMachine.check _ 80 _ _ (by rfl)
  have st : Eqv (row (back r)) (value handle stagesB F) state :=
    ((second r).fire (U ⋄ (K ⋄ (U ⋄ K ⋄ K))) U marker).trans (arg _ (d tt))
  apply complete (back r) (.inr (by intro e;cases e)) rfl (second r)
    handle (B (pad 4 K)) stagesB rfl cond st
  · exact SingleMachine.check _ 138 _ _ (by rfl)
  exact SingleMachine.check _ 99 _ _ (by rfl)

theorem odd (n : Nat) :
    let r := SingleShadowSquare.square (2*n+1)
    Complete (basis (row (front r))) ∧ Complete (basis (row (back r))) :=
  ⟨frontYes (SingleOrbitBase.odd n).1,backYes (SingleOrbitBase.odd n).1 (SingleOrbitBase.odd n).2⟩

end FrontierResearch.SingleOrbitSides
