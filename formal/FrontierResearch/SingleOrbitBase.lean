import FrontierResearch.SingleSoloProof

/-! Substitution, padding and two return equations for a terminal block. -/
namespace FrontierResearch.SingleOrbitBase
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

def eval (r : Block) (t : Raw) := run K K t (last r)

theorem read (a b x : Raw) (r : Block) : run a b x (last r) = eval r x := by
  induction r with
  | leaf => rfl
  | fork u v l g =>
    rw [last,run,l,g];rfl

theorem step (r : Block) (h : Eqv c x y) : Eqv c (eval r x) (eval r y) := by
  induction r with
  | leaf => exact h
  | fork _ _ u v => exact Conv.ap u v

theorem applyK (c : Row) (p q : Raw) : Eqv c (K ⋄ p ⋄ q) p := SingleLive.equation .k

theorem plug (h : Eqv c x y) (u : Eqv c s t) : Eqv c (x ⋄ s) (y ⋄ t) :=
  Conv.ap h u

theorem left (h : Eqv c x y) (v : Raw) : Eqv c (x ⋄ v) (y ⋄ v) :=
  SingleMachine.push h v

theorem strip (h : Eqv c x (K ⋄ y)) (p : Raw) : Eqv c (x ⋄ p) y :=
  (left h p).trans (applyK _ _ _)

theorem erase (r : Block) (c : Row) (x : Raw) :
    Eqv c (eval r (pad (SingleRetract.degrees r) x)) x := by
  induction r generalizing x with
  | leaf => exact .refl _
  | fork u v ih _ =>
    rw [SingleRetract.degrees]
    change Eqv c (eval u _ ⋄ eval v _) x
    have b : pad (SingleRetract.degrees u + 1) x = pad (SingleRetract.degrees u) (K ⋄ x) := by
      generalize SingleRetract.degrees u = i
      induction i with
      | zero => rfl
      | succ i f => exact congrArg (K ⋄ ·) f
    rw [b]
    exact strip (ih _) _

def Holds (r : Block) := ∀ {c : Row} {t : Raw}, Eqv c (t ⋄ t) (K ⋄ t) →
    Eqv c (eval r t) (K ⋄ t)

def Sends (r : Block) := ∀ {c : Row} {t : Raw}, Eqv c (t ⋄ t) K → Eqv c (eval r t) K

open SingleShadowSquare (square)

theorem odd (n : Nat) : Holds (square (2*n+1)) ∧ Sends (square (2*n+1)) := by
  induction n with
  | zero => exact ⟨fun h => h,fun h => h⟩
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,square,square]
    constructor
    · intro c t h
      have a := ih.1 h
      have z := strip a (eval (square (2*n+1)) t)
      exact (plug z z).trans h
    intro c t h
    have a := ih.2 h
    have z := plug a a
    exact strip z _

structure Kit (c : Row) (r : Block) where
  W : Raw → Raw → Raw
  fire : ∀ a b x, Eqv c (W a b ⋄ x) (b ⋄ (a ⋄ x) ⋄ eval r x)

end FrontierResearch.SingleOrbitBase
