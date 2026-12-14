import FrontierResearch.SingleRecognize

/-! One decision test for two single-use binders, conditional on the
positive powers theorem. Finite simple types for the primitive imply the
syntactic promise. No judgment types a program or a target. -/
namespace FrontierResearch.SingleSimple
open SingleDecision (copies noXX)
open SingleShape (once letter)
open SingleDirect (Clean root)
open SingleFour (count)
open SingleRecognize (Powers)
open TriadRows (Row hole)
open LastBlock (basis)

inductive Ty
  | atom
  | arr (dom cod : Ty)

inductive Gives (Γ : V 3 → Ty) : Row → Ty → Prop
  | arg (v : V 3) : Gives Γ (.leaf v) (Γ v)
  | ap {p q d e} : Gives Γ p (.arr d e) → Gives Γ q d → Gives Γ (.fork p q) e

def Typed (c : Row) := ∃ Γ a, Gives Γ c a

def size : Ty → Nat
  | .atom => 1
  | .arr a b => size a + size b + 1

theorem origin (h : Gives Γ c e) (v : root c = .leaf i) : size e ≤ size (Γ i) := by
  induction h with
  | arg j =>
    change Body.leaf j = Body.leaf i at v
    cases v
    exact Nat.le_refl _
  | ap _ _ f _ =>
    have a := f v
    rw [size] at a
    omega

theorem mismatch (h : Gives Γ p (.arr d e)) (g : Gives Γ q d)
    (v : root p = .leaf i) : q ≠ .leaf i := by
  rintro rfl
  cases g
  have a := origin h v
  rw [size] at a
  omega

theorem clean (h : Gives Γ c e) (i : Bool) : Clean i c := by
  induction h with
  | arg => trivial
  | ap a b f g =>
    exact ⟨f,g,by cases i <;> exact mismatch a b⟩

theorem no_square (h : Gives Γ c e) : noXX c := by
  induction h with
  | arg => trivial
  | ap a b f g =>
    refine ⟨f,g,?_⟩
    rintro rfl
    exact mismatch a b (i := none) rfl

def Occurrences (c : Row) := once c ∨ ∃ i, copies c = 1 ∧ count (!i) c = 1

def Promise (c : Row) :=
  (once c ∧ noXX c) ∨ ∃ i, Clean i c ∧ copies c = 1 ∧ count (!i) c = 1

theorem promise (v : Typed c) (o : Occurrences c) : Promise c := by
  obtain ⟨_,_,h⟩ := v
  rcases o with a | ⟨i,x,b⟩
  · exact .inl ⟨a,no_square h⟩
  · exact .inr ⟨i,clean h i,x,b⟩

def accepts (c : Row) := SingleDecision.accepts c || SingleRecognize.accepts false c

theorem necessary (h : Promise c) (v : Complete (basis c)) : accepts c := by
  apply Bool.or_eq_true_iff.mpr
  rcases h with ⟨o,s⟩ | ⟨i,a,x,b⟩
  · exact .inl ((SingleDecision.decision o s).mp v)
  have w := SingleRecognize.necessary a x b v
  rw [(SingleRecognize.parse w).1] at w
  exact .inr w

theorem sufficient (powers : Powers) (h : accepts c) : Complete (basis c) := by
  rcases Bool.or_eq_true_iff.mp h with v | v
  · obtain ⟨_,_,_,rfl⟩ := SingleDecision.read v
    exact LastBlock.shape_complete _ _ _
  · exact SingleRecognize.sufficient powers v

theorem decision (powers : Powers) (h : Promise c) :
    Complete (basis c) ↔ accepts c := ⟨necessary h,sufficient powers⟩

theorem typed (powers : Powers) (h : Typed c) (o : Occurrences c) :
    Complete (basis c) ↔ accepts c := decision powers (promise h o)

end FrontierResearch.SingleSimple
