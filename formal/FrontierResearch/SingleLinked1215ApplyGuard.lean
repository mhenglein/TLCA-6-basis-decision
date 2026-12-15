import FrontierResearch.SingleLinked1215Dead

/-! Applying one argument to a peak with guarded target. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)

/-- The operand is the actual top of the input list. If the target
is guarded a final lift can be paid for by a shift on that target. -/
theorem applyGuard (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (u : Peak x p (z::e) s i) (a : On rule x s m) (g : Guard x) :
    Guard (p ⋄ z) := by
  induction i using Nat.strongRecOn generalizing p x z e s m with
  | ind i ih =>
    cases u with
    | step d v => exact .step (.left d) (ih _ (by omega) (by omega) v a g)
    | k => exact .step .k g
    | u => exact .left g
    | @pair _ c b _ _ mid _ f j r len w =>
      have atC : On rule (c ⋄ z) mid (j+m) := .left (summit w a)
      have top := (peaks no free).1 (by omega) r atC (by rw [List.length_cons,len])
      have low := ih _ (by omega) (by omega) w a g
      exact .step fire (ih _ (by omega) (by omega) top atC low)
    | lift h w =>
      obtain ⟨_,_,_,sh⟩ := shift no (by omega) g w a
      have := sh.price
      have act := exitActive sh.exit a
      have top := (peaks no free).1 (by omega) sh.pass act sh.gain
      exact peakGuard ((peaks no free).2 (by omega) h top act)

theorem maxGuard (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (u : Pass rule p x (z::e) s i) (len : e.length=s.length)
    (a : On rule x s m) (g : Guard x) : Guard (p ⋄ x ⋄ z) :=
  applyGuard no free le ((peaks no free).1 (by omega) u a (by rw [List.length_cons,len])) a g

/-- A shaped operator with a unary first slot can only pass
neutrally at the terminal triple. -/
theorem unaryTerminal (no : ¬Earn N) (le : i≤N)
    (head : Path rule p (.u ⋄ y ⋄ w)) (d : Path rule y (.k ⋄ v) ∨ Path rule y (.u ⋄ v))
    (u : Pass rule p z e s i) (len : e.length=s.length) (a : On rule z s m) :
    TakesEnd z e s p i := by
  apply endPast head u
  intro j b q
  cases casesPass q with
  | step bad => exact (stuckU bad).elim
  | inner f h =>
    have A := (upper no (by omega) f (.right h a)).1
    rw [List.length_cons] at A
    have := unaryLoses d h
    exact False.elim (by omega)
  | endBlock f h => exact .endBlock f h

theorem terminalChoice (no : ¬Earn N) (free : ¬Encounter N)
    (le : i<N) (u : TakesEnd z e s p i) (len : e.length=s.length)
    (a : On rule z s m) :
    Tier (p ⋄ z) e i ∨ ∃ l j, j<i ∧ EvenWalk z l s j := by
  induction u with
  | step d _ ih =>
    rcases ih (by omega) with t|⟨_,_,price,g⟩
    · exact .inl (tierPre (.left d) t)
    exact .inr ⟨_,_,by omega,g⟩
  | @endBlock _ _ mid _ _ f h =>
    have A := (upper no (by omega) f (along h a)).1
    have B := walkUpper no (by omega) h a
    by_cases eq : mid.length=s.length
    · exact .inr ⟨_,_,by omega,_,_,h,eq⟩
    have top := (peaks no free).1 (by omega) f (along h a) (by omega)
    exact .inl ⟨_,_,_,_,by omega,.step fire top,along h a⟩

end FrontierResearch.SingleLinked1215
