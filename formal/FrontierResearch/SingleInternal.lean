import FrontierResearch.SingleShortBlock
import FrontierResearch.SingleWordDecision

/-! Erase the two external arguments of a marked-head path when a term without K always has at least three internal arguments. -/
namespace FrontierResearch.SingleInternal
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleArity (arity shape)
open SingleHead (Hit atF)
open SingleWord (form net Word)
open SingleSpelling (Spec row M)
variable {s : Spec}

def free : Raw → Prop
  | .k => False
  | p ⋄ q => free p ∧ free q
  | _ => True

theorem run (c : Row) (v : free a) (h : free b) (j : free z) : free (SingleTrace.run a b z c) := by
  induction c with
  | leaf i => match i with
    | none => exact j
    | some none => exact h
    | some (some none) => exact v
  | fork p q f g => exact ⟨f,g⟩

theorem keep (d : Step c p q) (h : free p) : free q := by
  induction d with
  | k => exact h.1.1.elim
  | u => exact run _ h.1.1.2 h.1.2 h.2
  | left _ ih => exact ⟨ih h.1,h.2⟩

theorem slots (j : 2 ≤ M s) (d : Step (row s) p q) (h : free p) :
    3 ≤ arity q := by
  induction d with
  | k => exact h.1.1.elim
  | left _ ih => exact Nat.le_succ_of_le (ih h.1)
  | @u a b z =>
    let v := net (SinglePairing.copies s.m) s.w (SinglePairing.copies s.r)
    have e := SingleSuffix.unique (Step.u (c := row s) (a := a) (b := b) (z := z))
      (SingleStation.action v a b z)
    rw [e,shape,SingleStation.length]
    have l : (v.before a).length = s.m := by
      change (SingleWord.fill a (List.replicate s.m SingleShape.dot)).length = s.m
      rw [SingleWord.fill,List.length_map,List.length_replicate]
    have k : v.k = s.r := List.length_replicate
    unfold M at j
    omega

theorem short (h : Partial p) : arity p < 3 := by cases h <;> simp [arity]

theorem trim (j : 2 ≤ M s) (h : free p) (l : 3 ≤ arity p)
    (e : Path (row s) (p ⋄ X ⋄ X) q) (b : atF q) :
    ∃ y, Path (row s) p y ∧ atF y ∧ 3 ≤ arity y := by
  generalize f : p ⋄ X ⋄ X = t at e
  induction e generalizing p with
  | done => subst_vars;exact ⟨_,.done,b,l⟩
  | more m _ ih =>
    subst_vars
    rcases classify (row s) p with ⟨_,_,u⟩|⟨y,v⟩|part
    · exact (SingleProbe.neutral_stuck (.arg (.arg u)) m).elim
    · obtain ⟨_,g,r,k⟩ := ih (keep v h) (slots j v h) b
        (SingleSuffix.unique (.left (.left v)) m)
      exact ⟨_,.more v g,r,k⟩
    · exact (Nat.not_lt_of_le l (short part)).elim

theorem pure (d : Word) : free (form .u F d) := by
  induction d with
  | start => exact ⟨trivial,trivial⟩
  | L _ ih => exact ⟨trivial,ih⟩
  | D _ ih => exact ⟨ih,trivial⟩

theorem around (p : Raw) (l : List Raw) (h : atF p) : atF (stack p l) := by
  induction l generalizing p with
  | nil => exact h
  | cons _ _ ih => exact ih _ h

theorem inner (j : 2 ≤ M s) (v : s.m ≤ 1) (g : SingleHot.HasD s.w) (d : Word) :
    ∃ y, Path (row s) (form .u F (.D (.D d))) y ∧ atF y ∧ 3 ≤ arity y := by
  have a : SingleShortHold.Setup s.m s.r s.w .u := ⟨v,g,.u,.done⟩
  obtain ⟨l,_,f⟩ := SingleShortHold.double a F d X X
  refine trim j (pure _) ?_ f (around F _ rfl)
  change 3 ≤ arity (form .u F d)+1+1
  obtain ⟨_,b,t⟩ := SingleWord.center d .u F
  rw [t,shape]
  omega

open SingleProbe (Matches moves)
open SingleWordStock (U sigma)
open SingleSpelling (spell)
open SingleLength (Added before)

theorem mirror (x : T n) (d : Word) :
    Matches (row s) x (form .u F d) (spell (U s) x d) := by
  induction d with
  | start => exact .ap .u .f
  | L d ih => exact .ap .u ih
  | D d ih => exact .ap ih .u

theorem read {x y : T n} (e : Matches c x p y) (h : atF p) : Added x (arity p) y := by
  induction e with
  | x => cases h
  | f => exact .same (.refl _)
  | k | u => exact h.elim
  | ap _ _ ih _ => exact .push (ih h) (.refl _)

theorem appends (j : 2 ≤ M s) (v : s.m ≤ 1) (g : SingleHot.HasD s.w) (d : Word) :
    ∃ t, 3 ≤ t ∧ ∀ {n} (x : T n), Added x t (sigma s d x) := by
  obtain ⟨y,e,b,h⟩ := inner j v g d
  refine ⟨arity y,h,fun {n} x => ?_⟩
  obtain ⟨_,m,r⟩ := moves e (mirror x _)
  exact before (read m b) r

end FrontierResearch.SingleInternal
