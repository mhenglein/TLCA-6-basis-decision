import FrontierResearch.Diagonal

/-! Numeral conventions in equational combinatory logic. Two composition
terms need agree only after three arguments. Their numerals need not be
equal as values. A closed converter suffices to transfer representability. -/
namespace FrontierResearch.Numerals
open Diagonal
local infixl:70 " ·ₐ " => CL.ap

def Composition (b : CL) :=
  ∀ f g x, Eqv (b ·ₐ f ·ₐ g ·ₐ x) (f ·ₐ (g ·ₐ x))

def num (b : CL) : Nat → CL
  | 0 => CL.k ·ₐ clI
  | n+1 => CL.s ·ₐ b ·ₐ num b n

theorem compact (n : Nat) : num clB n = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num, numeral, ih]

/-- Abstract x in x f a using the S and K equations only. -/
def applyTwo (f a : CL) :=
  CL.s ·ₐ (CL.s ·ₐ clI ·ₐ (CL.k ·ₐ f)) ·ₐ (CL.k ·ₐ a)

theorem apply_two (f a x : CL) : Eqv (applyTwo f a ·ₐ x) (x ·ₐ f ·ₐ a) := by
  have q := (Eqv.s_rule clI (CL.k ·ₐ f) x).trans
    (.ap (cl_i x) (.k_rule f x))
  exact (Eqv.s_rule _ _ x).trans (.ap q (.k_rule a x))

def converter (b : CL) := applyTwo (CL.s ·ₐ b) (CL.k ·ₐ clI)

theorem iterate {b : CL} (comp : Composition b) (c : CL) (n : Nat) :
    Eqv (num b n ·ₐ (CL.s ·ₐ c) ·ₐ (CL.k ·ₐ clI)) (num c n) := by
  let f := CL.s ·ₐ c
  let a := CL.k ·ₐ clI
  induction n with
  | zero => exact (Eqv.app_right (.k_rule clI f) a).trans (cl_i a)
  | succ n ih =>
    have q := (Eqv.app_right (.s_rule b (num b n) f) a).trans
      (comp f (num b n ·ₐ f) a)
    exact q.trans (.ap (.refl _) ih)

theorem convert {b : CL} (comp : Composition b) (c : CL) (n : Nat) :
    Eqv (converter c ·ₐ num b n) (num c n) :=
  (apply_two _ _ _).trans (iterate comp c n)

def transport (b d : CL) :=
  clB ·ₐ converter clB ·ₐ (clB ·ₐ d ·ₐ converter b)

/-- Compose the old program with two closed converters. -/
theorem transfer {b d : CL} (comp : Composition b) (f : Nat → Nat)
    (hf : ∀ n, Eqv (d ·ₐ num b n) (num b (f n))) (n : Nat) :
    Eqv (transport b d ·ₐ numeral n) (numeral (f n)) := by
  rw [← compact, ← compact]
  have cin : Eqv (converter b ·ₐ num clB n) (num b n) := convert cl_b b n
  have middle := (cl_b d (converter b) (num clB n)).trans
    ((Eqv.ap (.refl d) cin).trans (hf n))
  exact (cl_b _ _ _).trans ((Eqv.ap (.refl (converter clB)) middle).trans
    (convert comp clB (f n)))

end FrontierResearch.Numerals
