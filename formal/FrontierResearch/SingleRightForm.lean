import FrontierResearch.SingleTwinProof

/-! Read off all selected occurrences for the single right triple. -/
namespace FrontierResearch.SingleRightForm
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (basis)

abbrev tri : Row := .fork hole (.fork hole hole)
abbrev rule : Row := .fork (.fork gr (.fork kr hole)) tri
abbrev Q (t : Raw) := t ⋄ t
abbrev R (t : Raw) := t ⋄ Q t

theorem fire {a b t : Raw} : Step rule (.u ⋄ a ⋄ b ⋄ t) (b ⋄ (a ⋄ t) ⋄ R t) := .u

theorem terminal {i : V 3} {e r : List Raw} {n : Nat} {a b z : Raw}
    (w : Walk rule a b z tri i e r n) : i=thd := by
  cases w with
  | left h => cases h;rfl
  | right _ g =>
    cases g with
    | left h | right _ h => cases h;rfl

inductive Route : Raw → Raw → List Raw → List Raw → Nat → Prop
  | step {p q t e r n} : Step rule p q → Pass rule q t e r n →
      Route p t e r (n+1)
  | k {t y e} : Route .k t (y::e) e 1
  | u {t y z e r n} : Pass rule y (t ⋄ z) (R z::e) r n →
      Route .u t (y::z::e) (z::r) (n+1)
  | one {a t z e} : Route (.u ⋄ a) t (z::e) ((a ⋄ z)::R z::e) 1
  | inner {a b t e s r n m} :
      Pass rule b (a ⋄ t) (R t::e) s n → Pass rule a t s r m →
      Route (.u ⋄ a ⋄ b) t e r (n+m+1)
  | endBlock {a b t e s r n m} :
      Pass rule (b ⋄ (a ⋄ t)) (R t) e s n →
      Walk rule a b t tri thd s r m →
      Route (.u ⋄ a ⋄ b) t e r (n+m+1)

variable {a b t z p q x y : Raw} {e r s l : List Raw} {i j k n m N : Nat}

theorem casesPass (v : Pass rule p t e r n) : Route p t e r n := by
  cases v with
  | step s u => exact .step s u
  | k => exact .k
  | @u t y z e r n g =>
    unfold rule at g
    cases g with
    | right _ w => cases terminal w
    | left w =>
      cases w with
      | left w => cases w
      | right b w =>
        cases w with
        | right _ u => cases u
        | left u =>
          cases u
          exact .u b
  | @one a t z e r n g =>
    unfold rule at g
    cases g with
    | right _ w => cases terminal w
    | left w =>
      cases w with
      | left u =>
        cases u
        exact .one
      | right _ w =>
        cases w with
        | left u | right _ u => cases u
  | @two a b t e r n g =>
    unfold rule at g
    cases g with
    | right p w =>
      exact .endBlock p w
    | left w =>
      cases w with
      | left u => cases u
      | right b w =>
        cases w with
        | left u => cases u
        | right p u =>
          cases u
          exact .inner b p

end FrontierResearch.SingleRightForm
