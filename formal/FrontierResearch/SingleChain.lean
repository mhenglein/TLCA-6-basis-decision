import FrontierResearch.SingleFactor
import FrontierResearch.SingleCascade

/-! Arbitrary left factors with one common weight suffice. The stored
value receives five arguments, so it can read the fourth while
discarding the others. -/
namespace FrontierResearch.SingleChain
open T SingleWire SingleLength SingleRear SingleFactor
open SingleShape (Block dot)
open SingleRetract (eval)
open SingleSeries (pad old_pad)
open LastBlock (basis)

def build (r : Block) (w : Nat) : Nat → T 1
  | 0 => W r (U r) (W r (U r ⬝ L r w) (base r))
  | i+1 => W r k (build r w i)

theorem count (r : Block) (w i : Nat) (x : T 1) :
    Added (k ⬝ eval (store r w (pad i x)) r) (i+2) (build r w i ⬝ x) := by
  induction i generalizing x with
  | zero => exact .push (.push (.same (load _ _)) (act _ _ _ _)) (act _ _ _ _)
  | succ i ih =>
    have e := ih (k ⬝ x)
    rw [← show pad (i+1) x = pad i (k ⬝ x) from pad_add i 1 x] at e
    exact .push e (act _ _ _ _)

theorem old_build (r : Block) (w i : Nat) : Known r (build r w i) := by
  induction i with
  | zero =>
    have a : Known r (L r w) := box_old (old_pad w (old_k _)) (old_k _)
    exact known (old_u _) (known (old_ap (old_u _) a) (base_old _))
  | succ i ih => exact known (old_k _) ih

variable {r : Block} {w : Nat}

theorem insert (c : Chain w (i+1) r) (x : T 1) :
    Conv (build r w i ⬝ x) (store r w (pad i x)) := by
  have z := arg k (read (r := r) (y := pad i x) c)
  exact remove (i+2) 0 (SingleTail.shift z (count r w i x))

/-- The fourth argument y (R z) is selected and one last argument
is discarded. Both occurrences of the repeated tail remain unrestricted. -/
theorem extract (r : Block) (w : Nat) (y : T 1) :
    Conv (store r w y ⬝ pad 3 k) (y ⬝ eval (pad 3 k) r) := by
  have e := open_store r w y (pad 3 k)
  have a : Added (pad 3 (k : T 1)) 3
      (pad 3 k ⬝ A w ⬝ eval k r ⬝ eval (eval (pad 3 k) r) r) :=
    extra (extra (extra (.same (.refl _)) _) _) _
  exact e.trans ((push (push (remove 3 0 a) _) _).trans (k_two _ _))

def program (r : Block) (w d : Nat) :=
  W r (build r w (d+2)) (U r ⬝ pad 4 k)

theorem wrap (c : Chain w (d+3) r) : Wraps (program r w d) d := by
  intro x
  have v := (act r (build r w (d+2)) (U r ⬝ pad 4 k) x).trans
    ((act _ _ _ _).trans (push (.ap (insert c x) (k_two _ _)) _))
  exact v.trans ((push (extract _ _ _) _).trans ((push (k_two _ _) _).trans (k_two _ _)))

theorem depth (c : Chain w (d+3) r) : Depth r d :=
  ⟨_,known (old_build _ _ _) (old_ap (old_u _) (old_pad 4 (old_k _))),wrap c⟩

theorem complete (c : Chain w h r) (p : 5 ≤ h) : Complete (basis (rule r)) := by
  obtain ⟨d,rfl⟩ : ∃ d, h = d+5 := ⟨h-5,by omega⟩
  exact SingleParity.of_depth (mixed c) (depth c) (by omega)

theorem squares (h : Nat) : Chain 9 h (SingleCascade.cascade h) := by
  induction h with
  | zero => exact .nil
  | succ h ih =>
    exact .cons (a := dot) (b := dot) (by simp [weight]) ih

theorem trailing (h : Nat) (p : 5 ≤ h) : Complete (basis (SingleCascade.rule h)) :=
  complete (squares h) p

end FrontierResearch.SingleChain
