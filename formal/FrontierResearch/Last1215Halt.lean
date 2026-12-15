import FrontierResearch.Last1215Separation
import FrontierResearch.Halting

/-! A halting equivalence for the literal pair. Two cost comparisons
are separate. The first reflects interpreter steps, the second runs on
ordinary SK and reflects a transition of the source machine. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open T Parallel Head
open HaltCost (Strict)
open SingleArbitrary1215 (toSteps rawPath dropK feed fill tw reduceTag selectFirst selectLast)
open Cancel (steps_conv)

variable {n h : Nat} {m : CL} {g b d p q s t x y z : T n}

open Turing (TM Halts Runs simulate)
open HaltRun (Red Begin config)
open SingleTrace (interp F X)
open Diagonal (Eqv)
variable {v w : CL}

theorem red (r : Red v w) : Steps (ordinary v) (ordinary w) := by
  induction r with
  | refl => exact .refl _
  | trans _ _ p q => exact p.trans q
  | ap _ _ p q => exact p.app q
  | k_rule a b => exact applyK a b
  | s_rule f r x => exact toSteps (applyS f r x)

theorem begins (r : Begin v w) : Strict (ordinary v) (ordinary w) := by
  induction r with
  | s f r x => exact applyS f r x
  | left _ x p => exact HaltCost.left p (ordinary x)
  | thenR _ a p => exact HaltCost.extend p (red a)

theorem shorter (r : Begin v w) (p : Timed (observe v) name i) :
    ∃ j, Timed (observe w) name j ∧ j < i :=
  HaltCost.decrease p (HaltCost.left (HaltCost.left (begins r) (interp sk F)) (interp sk X))

theorem terminates (M : TM n a) {q l r i}
    (p : Timed (observe (config M q l r)) name i) : ∃ b, Halts M q l r b := by
  induction i using Nat.strongRecOn generalizing q l r with
  | ind i ih =>
    have step := HaltRun.transition M q l r
    cases e : M.step q (Turing.top M.blank r) with
    | halt b => exact ⟨b,.stop e⟩
    | right q' w =>
      rw [e] at step
      obtain ⟨j,next,lt⟩ := shorter step p
      obtain ⟨b,y⟩ := ih j lt next
      exact ⟨b,.right e y⟩
    | left q' w =>
      rw [e] at step
      obtain ⟨j,next,lt⟩ := shorter step p
      obtain ⟨b,y⟩ := ih j lt next
      exact ⟨b,.left e y⟩

abbrev source (M : TM n a) (xs : List Bool) := HaltResult.program M xs

theorem acceptsZero (M : TM n a) (xs : List Bool) :
    Accepts (source M xs) ↔ Runs M xs false := by
  constructor
  · intro win
    obtain ⟨_,p⟩ := Timed.measure (expose_name ((exactly _).mp win))
    obtain ⟨b,y⟩ := terminates M p
    cases b with
    | false => exact y
    | true => exact (one (simulate y) win).elim
  intro y
  exact zero (simulate y)

theorem acceptsFrom (M : TM n a) (xs : List Bool)
    (e : Eqv m (source (Halting.forgetBit M) xs)) :
    Accepts m ↔ ∃ b, Runs M xs b := by
  refine (same e).trans ((acceptsZero _ _).trans ?_)
  exact ⟨fun v => Halting.back M v,fun ⟨_,v⟩ => Halting.forward v⟩

def height (m : CL) := depth jump + depth (start m)
theorem heightOK (m : CL) : Enough m (2 * height m) := by
  unfold Enough height
  omega

def machineProgram (M : TM n a) (xs : List Bool) := source (Halting.forgetBit M) xs
def machineBody (M : TM n a) (xs : List Bool) :=
  let m := machineProgram M xs
  body m (2 * height m)

theorem machinePromise (M : TM n a) (xs : List Bool) : promise (machineBody M xs) :=
  promised _ _

theorem iffHalts (M : TM n a) (xs : List Bool) :
    Complete [⟨3,machineBody M xs⟩,K] ↔ ∃ b, Runs M xs b :=
  (exactTest (heightOK _)).trans (acceptsFrom M xs (.refl _))

theorem stops (b : Bool) (xs : List Bool) :
    Complete [⟨3,machineBody (Halting.immediate b) xs⟩,K] :=
  (iffHalts _ _).mpr ⟨b,.stop rfl⟩

theorem runsForever (xs : List Bool) :
    ¬ Complete [⟨3,machineBody Halting.forever xs⟩,K] := by
  intro ok
  obtain ⟨_,h⟩ := (iffHalts _ _).mp ok
  exact Halting.no_stop h

theorem moving (b : Bool) (xs : List Bool) :
    Complete [⟨3,machineBody Turing.bounce (b::xs)⟩,K] :=
  (iffHalts _ _).mpr ⟨b,Turing.first_bit b xs⟩

end FrontierResearch.Last1215
