import FrontierResearch.SingleArbitrary1215Decision
import FrontierResearch.Halting

/-! A direct halting equivalence, in addition to the separation proof.
The literal test is converted to a dispatcher expression first. Only the
latter expression is used to compare the lengths of head paths. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open T Parallel Head
open Turing (TM top Halts Runs simulate)
open HaltCost (Strict)
open HaltRun (Red Begin config)
abbrev source (M : TM n a) (xs : List Bool) := HaltResult.program M xs

variable {m v w : CL} {g : T l}

theorem interpretRed (h : Acts m g) (r : Red v w) :
    Steps (translate g v) (translate g w) := by
  induction r with
  | refl => exact .refl _
  | trans _ _ p q => exact p.trans q
  | ap _ _ p q => exact (betaMap l).dispatch (.refl k) (.refl g) p q
  | k_rule a b => exact toSteps (lawK h (translate g a) (translate g b))
  | s_rule f r x => exact toSteps (lawS h (translate g f) (translate g r) (translate g x))

theorem interpretBegin (h : Acts m g) (r : Begin v w) :
    Strict (translate g v) (translate g w) := by
  induction r with
  | s f r x => exact lawS h (translate g f) (translate g r) (translate g x)
  | left _ x p => exact actionLeft g p (translate g x)
  | thenR _ a p => exact HaltCost.extend p (interpretRed h a)

abbrev witness : T 2 := var none
def observeName (g : T 2) (v : CL) := observation g v ⬝ witness ⬝ k

theorem shorter {g : T 2} (h : Acts m g) (r : Begin v w)
    (p : Timed (observeName g v) witness i) :
    ∃ j, Timed (observeName g w) witness j ∧ j < i := by
  have e := interpretBegin h (r.left .k)
  have z := actionLeft g e k
  exact HaltCost.decrease p (HaltCost.left (HaltCost.left z witness) k)

/-- Keep the same operator g throughout the run, even after the first
transition changes the SK source. -/
theorem terminates (M : TM n a) {g : T 2} (h : Acts m g)
    {q l r i} (p : Timed (observeName g (config M q l r)) witness i) :
    ∃ b, Halts M q l r b := by
  induction i using Nat.strongRecOn generalizing q l r with
  | ind i ih =>
    have step := HaltRun.transition M q l r
    cases e : M.step q (top M.blank r) with
    | halt b => exact ⟨b,.stop e⟩
    | right q' w =>
      rw [e] at step
      obtain ⟨j,next,lt⟩ := shorter h step p
      obtain ⟨b,y⟩ := ih j lt next
      exact ⟨b,.right e y⟩
    | left q' w =>
      rw [e] at step
      obtain ⟨j,next,lt⟩ := shorter h step p
      obtain ⟨b,y⟩ := ih j lt next
      exact ⟨b,.left e y⟩

/-- Compare to an equivalent source using only the operator of the
actual input. There is no assumption that replacing m preserves its basis. -/
theorem mustHaltFrom (M : TM n a) (xs : List Bool) (eq : Diagonal.Eqv m (source M xs))
    (ok : Complete (input m)) : ∃ b, Runs M xs b := by
  have rel := advanceLeft (ruleTerm m 2) (respect (acts m 2) (eq.app_right .k)) k
  have testK := rel.symm.trans (necessary ok)
  have v := ((Conv.ap (Conv.ap testK (.refl witness)) (.refl k)).trans (k_two witness k))
  obtain ⟨_,path⟩ := Timed.measure (expose_name v)
  exact terminates M (acts m 2) path

theorem mustHalt (M : TM n a) (xs : List Bool) (ok : Complete (input (source M xs))) :
    ∃ b, Runs M xs b :=
  mustHaltFrom M xs (.refl _) ok

theorem acceptsFrom (M : TM n a) (xs : List Bool) (eq : Diagonal.Eqv m (source M xs)) :
    Complete (input m) ↔ Runs M xs false := by
  constructor
  · intro h
    obtain ⟨b,y⟩ := mustHaltFrom M xs eq h
    cases b with
    | false => exact y
    | true => exact (one (eq.trans (simulate y)) h).elim
  · intro y
    exact zero (eq.trans (simulate y))

theorem acceptsZero (M : TM n a) (xs : List Bool) :
    Complete (input (source M xs)) ↔ Runs M xs false :=
  acceptsFrom M xs (.refl _)

def machineBody (M : TM n a) (xs : List Bool) : Body 3 :=
  body (source (Halting.forgetBit M) xs)

theorem machinePromise (M : TM n a) (xs : List Bool) : promise (machineBody M xs) :=
  promised _

theorem iffHalts (M : TM n a) (xs : List Bool) :
    Complete [⟨3,machineBody M xs⟩,K] ↔ ∃ b, Runs M xs b := by
  refine (acceptsZero (Halting.forgetBit M) xs).trans ?_
  exact ⟨fun h => Halting.back M h,fun ⟨_,h⟩ => Halting.forward h⟩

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

end FrontierResearch.SingleArbitrary1215
