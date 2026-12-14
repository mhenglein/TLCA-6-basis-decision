import FrontierResearch.SingleSymbolParity

/-! The finite search covers every weight of this symbolic test. -/
namespace FrontierResearch.SingleSymbolBound
open SingleSymbol SingleFactor

open SingleShape (Block dot)
open Val

theorem skipTower (n m : Nat) : skip n (tower (m+n)) = tower m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [show m+(n+1)=m+1+n by omega,skip,ih]
    rfl

theorem markTower (w m : Nat) : step w mark (tower (m+5)) = tower m :=
  skipTower 4 m

theorem markTwice (m : Nat) :
    step (m+9) mark mark = tower m := skipTower 8 m

theorem large (w : Nat) (r : Block) :
    ∀ s t, r=.fork s t → weight r ≤ w → value w r = tower (w-weight r) := by
  induction r with
  | leaf => exact fun _ _ e => nomatch e
  | fork s t ih j =>
    intro _ _ _ h
    cases s with
    | leaf =>
      cases t with
      | leaf =>
        rw [weight,weight] at h ⊢
        obtain ⟨m,rfl⟩ : ∃ m, w=m+9 := ⟨w-9,by omega⟩
        rw [show m+9-(4+5)=m by omega]
        exact markTwice m
      | fork a b =>
        rw [weight] at h ⊢
        rw [value,value,j a b rfl (by omega)]
        rw [show w-weight (.fork a b) = w-(weight (.fork a b)+5)+5 by omega]
        exact markTower _ _
    | fork a b =>
      rw [weight] at h ⊢
      rw [value,ih a b rfl (by omega)]
      rw [show w-weight (.fork a b) = w-(weight (.fork a b)+1)+1 by omega]
      rfl

theorem noHeight (n : Nat) : height (tower n) = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,height,ih];rfl

theorem bound (h : ok r w) : w < weight r := by
  cases r with
  | leaf => contradiction
  | fork s t =>
    by_cases p : weight (.fork s t) ≤ w
    · unfold ok at h
      rw [large _ _ s t rfl p,noHeight] at h
      contradiction
    exact Nat.lt_of_not_ge p

/-- Exact for the symbolic test. Negative outcomes say nothing by
themselves about arbitrary K,U programs. -/
theorem exact_range (r : Block) : test r ↔ ∃ w, ok r w := by
  constructor
  · intro h
    obtain ⟨w,_,j⟩ := List.any_eq_true.mp h
    exact ⟨w,j⟩
  rintro ⟨w,h⟩
  exact List.any_eq_true.mpr ⟨w,List.mem_range.mpr (bound h),h⟩

theorem weightChain (c : Chain w h r) : height (value w r) = some h := by
  induction c with
  | nil => rfl
  | @cons a b t h e _ ih =>
    have u := large w _ a b rfl (Nat.le_of_eq e)
    rw [e,Nat.sub_self] at u
    rw [value,u]
    change (height (value w t)).map Nat.succ = _
    rw [ih]
    rfl

theorem acceptsChain (c : Chain w (h+1) r) : test r := by
  apply (exact_range _).mpr
  exact ⟨w,by unfold ok;rw [weightChain c]⟩

/-- An example outside the equal-weight chain grammar. Its inner left
comb evaluates to the unwrapped marker. -/
theorem other : test (.fork (.fork dot dot) (.fork (.fork (.fork dot dot) dot) dot)) := by
  decide

theorem rightTriple : test (.fork dot (.fork dot dot)) = false := by decide

theorem square : test (.fork dot dot) = false := by decide

end FrontierResearch.SingleSymbolBound
