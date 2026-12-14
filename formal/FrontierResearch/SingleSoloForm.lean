import FrontierResearch.SingleFourth
import FrontierResearch.SingleTimeLists

/-! Separate the selected walk in a lone perfect block. -/
namespace FrontierResearch.SingleSoloForm
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open SingleShadowSquare (node square)
open TriadRows (gr kr hole)

def rule (h : Nat) : Row := .fork (.fork gr (.fork kr hole)) (node (h+1))

def power (n : Nat) (z : Raw) := run .k .k z (node n)
abbrev R (h : Nat) := power (h+1)

theorem read (a b z : Raw) (i : Nat) : run a b z (node i) = power i z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change run a b z (node i) ⋄ run a b z (node i) = power i z ⋄ power i z
    rw [ih]

theorem fire {h : Nat} {a b z : Raw} :
    Step (rule h) (.u ⋄ a ⋄ b ⋄ z) (b ⋄ (a ⋄ z) ⋄ R h z) := by
  have s := Step.u (c:=rule h) (a:=a) (b:=b) (z:=z)
  change Step _ _ (b ⋄ (a ⋄ z) ⋄ run a b z (node (h+1))) at s
  rw [read] at s
  exact s

theorem lower (h : Nat) (t : Raw) :
    After (rule h) (R h t) (t ⋄ t) :=
  SingleTimeBound.compare (SingleTimeSquare.double h)

theorem terminal {h i n : Nat} {a b z : Raw} {e r : List Raw} {v : V 3} (w : Walk (rule h) a b z (node i) v e r n) :
    v=thd := by
  induction i generalizing e n with
  | zero => change Walk _ _ _ _ (.leaf thd) _ _ _ _ at w;cases w;rfl
  | succ i ih =>
    change Walk _ _ _ _ (.fork (node i) (node i)) _ _ _ _ at w
    cases w with
    | left p | right _ p => exact ih p

inductive Route (h : Nat) : Raw → Raw → List Raw → List Raw → Nat → Prop
  | step {p q t e r n} : Step (rule h) p q → Pass (rule h) q t e r n →
      Route h p t e r (n+1)
  | k {t y e} : Route h .k t (y::e) e 1
  | u {t y z e r n} : Pass (rule h) y (t ⋄ z) (R h z::e) r n →
      Route h .u t (y::z::e) (z::r) (n+1)
  | one {a t z e} : Route h (.u ⋄ a) t (z::e) ((a ⋄ z)::R h z::e) 1
  | inner {a b t e s r n m} :
      Pass (rule h) b (a ⋄ t) (R h t::e) s n → Pass (rule h) a t s r m →
      Route h (.u ⋄ a ⋄ b) t e r (n+m+1)
  | endBlock {a b t e s r n m} :
      Pass (rule h) (b ⋄ (a ⋄ t)) (R h t) e s n →
      Walk (rule h) a b t (node (h+1)) thd s r m →
      Route h (.u ⋄ a ⋄ b) t e r (n+m+1)

variable {H h n i j k m : Nat} {a b p q t x y z : Raw} {e s r : List Raw}

theorem casesPass (v : Pass (rule h) p t e r n) : Route h p t e r n := by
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
          rw [read] at b
          exact .u b
  | @one a t z e r n g =>
    unfold rule at g
    cases g with
    | right _ w => cases terminal w
    | left w =>
      cases w with
      | left u =>
        cases u
        rw [read]
        exact .one
      | right _ w =>
        cases w with
        | left u | right _ u => cases u
  | @two a b t e r n g =>
    unfold rule at g
    cases g with
    | right p w =>
      rw [read] at p
      exact .endBlock p w
    | left w =>
      cases w with
      | left u => cases u
      | right b w =>
        cases w with
        | left u => cases u
        | right p u =>
          cases u
          rw [read] at b
          exact .inner b p

theorem first (w : Pass (rule h) y (t ⋄ z) (R h z::e) r n) :
    Pass (rule h) .u t (y::z::e) (z::r) (n+1) := by
  rw [show R h z = run t y z (node (h+1)) from (read _ _ _ _).symm] at w
  exact .u (.left (.right w (.left .here)))

end FrontierResearch.SingleSoloForm
