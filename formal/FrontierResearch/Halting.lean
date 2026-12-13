import FrontierResearch.HaltResult

/-! The input to the basis problem is the image of the given machine
and word. It is complete exactly when the machine halts, with either bit. -/
namespace FrontierResearch.Halting
open Turing

def forgetBit (M : TM n a) : TM n a where
  start := M.start
  blank := M.blank
  digit := M.digit
  step q x := match M.step q x with
    | .halt _ => .halt false
    | .left p y => .left p y
    | .right p y => .right p y

theorem forward {M : TM n a} {q l r b} (h : Halts M q l r b) :
    Halts (forgetBit M) q l r false := by
  induction h with
  | stop e => exact .stop (by simp [forgetBit,e])
  | right e _ ih => exact .right (by simp [forgetBit,e]) ih
  | left e _ ih => exact .left (by simp [forgetBit,e]) ih

theorem back (M : TM n a) {q l r b} (h : Halts (forgetBit M) q l r b) :
    ∃ c, Halts M q l r c := by
  induction h with
  | @stop q l r b e =>
    cases m : M.step q (top M.blank r) with
    | halt c => exact ⟨c,.stop m⟩
    | left | right => simp [forgetBit,m] at e
  | @right q l r q' w b e _ ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c,.right ?_ h⟩
    cases m : M.step q (top M.blank r) <;> simp [forgetBit,m] at e
    rw [e.1,e.2]
  | @left q l r q' w b e _ ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c,.left ?_ h⟩
    cases m : M.step q (top M.blank r) <;> simp [forgetBit,m] at e
    rw [e.1,e.2]

def body (M : TM n a) (xs : List Bool) :=
  Packed.U (HaltResult.program (forgetBit M) xs)

def input (M : TM n a) (xs : List Bool) : List Rule := [⟨3,body M xs⟩,K]

theorem distinct (M : TM n a) (xs : List Bool) : (input M xs).Nodup :=
  Packed.distinct (HaltResult.program (forgetBit M) xs)

/-- Uniform reduction with K fixed and one ternary body. -/
theorem iff_halts (M : TM n a) (xs : List Bool) :
    Complete [⟨3,body M xs⟩,K] ↔ ∃ b, Runs M xs b := by
  refine (HaltResult.accepts_zero (forgetBit M) xs).trans ?_
  exact ⟨fun h => back M h,fun ⟨_,h⟩ => forward h⟩

def immediate (b : Bool) : TM 1 1 where
  start := none
  blank := none
  digit _ := none
  step _ _ := .halt b

def forever : TM 1 1 where
  start := none
  blank := none
  digit _ := none
  step _ _ := .right none none

theorem no_stop {q l r b} (h : Halts forever q l r b) : False := by
  induction h with
  | stop h => cases h
  | left _ _ ih | right _ _ ih => exact ih

theorem positive (b : Bool) (xs : List Bool) : Complete (input (immediate b) xs) :=
  (iff_halts _ _).mpr ⟨b,.stop rfl⟩

theorem negative (xs : List Bool) : ¬ Complete (input forever xs) := by
  intro complete
  obtain ⟨_,h⟩ := (iff_halts _ _).mp complete
  exact no_stop h

theorem moves (b : Bool) (xs : List Bool) : Complete (input bounce (b::xs)) :=
  (iff_halts _ _).mpr ⟨b,first_bit b xs⟩

end FrontierResearch.Halting
