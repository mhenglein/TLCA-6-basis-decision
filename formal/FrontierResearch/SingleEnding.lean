import FrontierResearch.SingleSections

/-! Unconditional word exclusions by the closed exchange target. No restriction on prefix sums, total weight or trailing length. -/
namespace FrontierResearch.SingleEnding
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleShape (Block dot)
open SingleWord
open SingleSection (Part)
open SingleWordTest (Ending)
open SingleReturn (To Returns)
open LastBlock (basis)

def part : Word → Part
  | .start => .start
  | .L w => .L (part w)
  | .D w => .D (part w) dot

theorem same (app : α → α → α) (a z : α) (w : Word) :
    fold app a z w = SingleSection.fold app a z (part w) := by
  induction w with
  | start => rfl
  | L _ ih | D _ ih => rw [fold,ih];rfl

theorem denied (p q : Block) (ps : List Block) (w : Word) (ts : List Block) :
    ¬ Represents (basis (rule (p :: q :: ps) (.D w) ts)) SingleReturn.turn := by
  have e := SingleSections.Chain.step .start dot (part w) dot
  have t := SingleSections.denied p q ps _ e dot (.head _) ts
  unfold rule
  rw [fold,same]
  exact t

theorem last (p q : Block) (ps : List Block) (w : Word) (ts : List Block) :
    ¬ Complete (basis (rule (p :: q :: ps) (.D w) ts)) :=
  fun h => denied p q ps w ts (h _)

def frame (s : SingleStation.Network) : SingleResolve.Frame where
  c := s.c
  before := s.before
  after := s.after
  first := id
  middle := s.middle
  leading := s.leading
  firstOld o := o
  trailing := s.trailing
  move := s.move
  heads a z := by
    obtain ⟨l,t,e,_,_⟩ := SingleStation.first s a z
    obtain ⟨x,k,r,g⟩ := SingleStation.second s a z
    have j := (List.cons.inj (e.symm.trans g)).2
    exact ⟨l,k,r,by rw [j] at e; exact e⟩

theorem returns (g : Returns c a) (w : Word) (z : Raw) : To c (form a z w) z := by
  induction w with
  | start => exact g _
  | L _ ih => exact SingleReturn.after (g _) ih
  | D _ ih => exact SingleReturn.arg ih _

theorem enough (ps ts : List Block) (w : Word)
    (v : ∀ a, Path (rule ps w ts) a .u → ∀ z, SingleHot.Strong (rule ps w ts) z (form a z w)) :
    ¬ Represents (basis (rule ps w ts)) SingleReturn.turn := by
  apply SingleResolve.denied (frame (net ps w ts))
  intro a o n e k
  have g := k a o (SingleSection.take e (mark w o))
  refine ⟨g,fun z => ?_⟩
  rcases g with j | j
  · exact returns j _ _
  · exact SingleReturn.fromTwo (v a j z)

theorem refuses (m : Nat) (ts : List Block) {w : Word} (e : Ending w) :
    ¬ Represents (basis (rule (List.replicate m dot) w ts)) SingleReturn.turn := by
  match m with
  | 0 => exact enough [] ts w (fun _ q z => SingleWordTest.zero q (SingleWordTest.later e) z e)
  | 1 => exact enough [dot] ts w (fun _ q z => SingleWordTest.one q (SingleWordTest.later e) z e)
  | m+2 => cases e <;> exact denied dot dot (List.replicate m dot) _ _

theorem ending (m : Nat) (ts : List Block) {w : Word} (e : Ending w) :
    ¬ Complete (basis (rule (List.replicate m dot) w ts)) :=
  fun h => refuses m ts e (h _)

end FrontierResearch.SingleEnding
