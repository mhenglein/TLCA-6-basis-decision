import FrontierResearch.SingleZeroRepeat

/-! Build the marked program at terminal LD. With two trailing copies use the predecessor's final D or final L to choose the startup position. -/
namespace FrontierResearch.SingleZeroRight
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleOneLoad (C)
open SingleBlankBase (Layers Data B rank)
open SingleSeries (old_pad)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleZeroFlow (Can)
open SingleBlankTrigger (Acts cost basic)
open SingleBlankLayer (inc acts)
variable {v : Layers}
open SingleZeroFlow (replace)
open SingleZeroFrame (Frame Mode)
variable {b : Frame s}
open SingleZeroAction (Ready)
open SingleBlankLayer (whole)
open SingleZeroMarked (value)
open SingleLength (Increases)
open SingleZeroRepeat (add)

theorem lastB (d : Data s) (e : s.w=.D (.L w)) (r : R s=2)
    (u : Can s (fun x => B s (value d (.both v) x))) : ∃ b : Frame s, Ready b := by
  have n : 2 < inc s (.both v) := SingleBlankLayer.large d.toScope _
  have m : Mode s (inc s (.both v)) := .inr ⟨r,by rw [rank,e],by omega⟩
  obtain ⟨b,a,g,o,h⟩ := SingleZeroMarked.choose d (.both v) m
  refine ⟨b,_,?_,h⟩
  have t := old_pad (cost (.L w) b.n) (old_ap (old_u _) o)
  apply replace (add d e u t)
  intro x
  have i : Increases (value d (.both v) x) b.n := by
    rw [g]
    exact whole d.toScope (acts d.toScope v _)
  apply SingleZeroTwo.two (h x) r i (by omega)
  rw [e]
  exact SingleZeroTwo.full i (.L w) (U s ⬝ a)

theorem lastA (d : Data s) (e : s.w=.D (.L w)) (r : R s=2)
    (u : Can s (fun x => B s (value d (.one v) x))) : ∃ b : Frame s, Ready b := by
  have m : Mode s 2 := .inr ⟨r,by rw [rank,e],Nat.le_refl _⟩
  obtain ⟨b,a,g,o,h⟩ := SingleZeroMarked.choose d v m
  refine ⟨b,_,?_,h⟩
  have t := old_pad (C s-1) (old_ap (old_u _) o)
  apply replace (add d e (add d e u t) (old_k _))
  intro x
  have i : Acts (value d (.one v) x) b.n := by
    rw [g,← r]
    exact basic d.toScope _
  exact SingleZeroTwo.one (h x) r i g
    (SingleZeroTwo.single d.toScope e (value d v x) (U s ⬝ a))

theorem ready (d : Data s) (e : s.w=.D (.L w)) : ∃ b : Frame s, Ready b := by
  obtain ⟨v,h,u⟩ := SingleZeroRepeat.double d e
  by_cases j : 3 ≤ R s
  · exact SingleZeroRepeat.wide d e j u
  have r : R s=2 := by have := d.r;omega
  cases v with
  | seed => contradiction
  | one v => exact lastA d e r u
  | both v => exact lastB d e r u

theorem deep (d : Data s) : SinglePump.Deep (row s) := by
  rcases d.ending with ⟨_,e⟩ | ⟨_,e⟩
  · obtain ⟨_,u⟩ := SingleZeroLeft.ready d e
    exact SingleZeroAction.deep u
  obtain ⟨_,u⟩ := ready d e
  exact SingleZeroAction.deep u

end FrontierResearch.SingleZeroRight
