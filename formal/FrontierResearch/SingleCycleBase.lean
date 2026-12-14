import FrontierResearch.SingleOrbitCheck

/-! At nonnegative gain, compare activation with the whole designated block. -/
namespace FrontierResearch.SingleCycleBase
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (last basis)
open SingleShape (Block dot)
open SingleShadowBase (same equal)
variable {c d x y : Row} {a b p t z q : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {w : Block} {v : V 3} {D : Int} {cut : Row → Bool}

def target (w : Block) := Body.fork (last w) (.fork hole hole)

abbrev T (w : Block) (z : Raw) := run .k .k z (target w)

theorem stable (a b z : Raw) (w : Block) :
    run a b z (target w) = T w z := by
  change run a b z (last w) ⋄ (z ⋄ z) = run .k .k z (last w) ⋄ (z ⋄ z)
  rw [SingleOrbitBase.read]
  rfl

theorem beneath (w : Block) (a b t : Raw) : After c (run a b t (last w)) t := by
  induction w with
  | leaf => exact refl
  | fork _ _ u v => exact both u v

theorem floor (w : Block) (t : Raw) : After c (T w t) t :=
  both (beneath w _ _ _) (both refl refl)

def Bound (c : Row) (w : Block) (p t : Raw) (e r : List Raw) : Prop :=
  e.length ≤ r.length+1 ∧
  (r.length ≤ e.length → (¬ Live c p ∨ Later c (p ⋄ t) (T w t))) ∧
  (e.length = r.length+1 → headK c (p ⋄ t) ∧
    (w=dot → headK c t → ¬ Live c p))

def IH (c : Row) (w : Block) (N : Nat) := ∀ {p t e r n m},
  Pass c p t e r n → On c t r m → n<N → Bound c w p t e r

theorem weak (h : Bound c w p t e r) (v : r.length ≤ e.length) :
    After c (p ⋄ t) t := by
  rcases h.2.1 v with d|u
  · exact both (any d) refl
  exact SingleTimeBase.trans (weaken u) (floor _ _)

end FrontierResearch.SingleCycleBase
