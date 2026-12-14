import FrontierResearch.SingleZeroDecision

/-! A third D exposes the marked head with no external input, even when the physical trailing count is one. -/
namespace FrontierResearch.SingleSoleTriple
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord (Word form rule)
open SingleHot (Strong HasD)
open SingleHeat (Template holds)
open SingleYield (Arrive early ap)
variable {w : Word}
local notation "C" => rule [] w []

def Inside (w : Word) (p : Raw) :=
  ∀ v z, Strong (rule [] w []) F v → Arrive (rule [] w []) (p ⋄ v ⋄ z) F 2

theorem call (p y v : Raw) :
    Path C (.u ⋄ p ⋄ y ⋄ v) (y ⋄ form p v w ⋄ p) :=
  SingleHeat.call (ts := []) .done _ _ _

theorem twice (p v z : Raw) :
    Path C (.u ⋄ p ⋄ .u ⋄ v ⋄ z) (p ⋄ form (form p v w) z w ⋄ form p v w) :=
  SingleArity.trans (ap (call p .u v) z) (call _ p z)

theorem next (t : Template w [] .u F p) (i : Inside w p) :
    Inside w (.u ⋄ p) ∧ Inside w (.u ⋄ p ⋄ .u) :=
  ⟨fun _ _ h => early (call _ _ _) (h _ _),
   fun _ _ h => early (twice _ _ _) (i _ _ (SingleHot.used (SingleHot.extend t.acts _ h) _ _))⟩

theorem sides (u : HasD w) (p : Word) :
    Inside w (form .u F p) ∧ Inside w (form .u F p ⋄ .u) := by
  induction p with
  | start =>
    exact next (SingleHeat.easy (SingleHot.init _ _) _) (fun _ _ _ => SingleHot.init _ _ _ _)
  | L p h => exact next (holds .done u F p).1 h.1
  | D p h => exact ⟨h.2,fun _ _ _ => (holds (ts := []) (a := .u) .done u F p).2.2 _ _⟩

theorem three (t : Template w [] .u F p) (i : Inside w p) :
    Arrive C (.u ⋄ p ⋄ .u ⋄ .u ⋄ .u) F 2 :=
  early (twice _ _ _) (i _ _ (SingleHot.used t.whole _ _))

theorem arrive (u : HasD w) (p : Word) :
    Arrive C (form .u F (.D (.D (.D p)))) F 2 := by
  induction p with
  | start =>
    exact three (SingleHeat.easy (SingleHot.init _ _) _) (fun _ _ _ => SingleHot.init _ _ _ _)
  | L p _ => exact three (holds .done u F p).1 (sides u p).1
  | D _ h => exact SingleYield.lower (SingleYield.afterwards h [.u]) (by decide)

open SingleSpelling (Spec row spell)
open SingleWordStock (U)
open SingleLength (Added)

theorem triple {s : Spec} (m : s.m=0) (r : s.r=0) (g : HasD s.w) (p : Word) :
    ∃ t, 2 ≤ t ∧ ∀ {n} (x : T n), Added x t (spell (U s) x (.D (.D (.D p)))) := by
  have v : row s = rule [] s.w [] := by unfold row;rw [m,r];rfl
  obtain ⟨l,b,h⟩ := arrive g p
  rw [← v] at h
  refine ⟨SingleArity.arity (stack F l),?_,fun {n} x => ?_⟩
  · rw [SingleArity.shape];omega
  obtain ⟨_,mch,e⟩ := SingleProbe.moves h (SingleInternal.mirror x _)
  exact SingleLength.before (SingleInternal.read mch (SingleInternal.around F l rfl)) e

end FrontierResearch.SingleSoleTriple
