import FrontierResearch.SingleUnitSelect

/-! For the two nontrivial resets the same selection reads different fixed prefixes. In each case it preserves the final state. -/
namespace FrontierResearch.SingleUnitShortReset
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (rank)
open SingleSoleBase (P)
open SingleSoleFire (fire)
open SingleSpot (Last)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (three)
open SingleUnitFrame (Frame Z I Ypos Hpos N bounds places)
variable {b : Frame s}
open SingleUnitTable (recvr YTable HTable yMore hMore)
open SingleUnitEntries (lowY during lowH)
open SingleUnitLayout (Layout Y H sy sh writesY writesH sizeY sizeH hitsY hitsH)
variable {d : Layout b}
open SingleUnitStart (Initial)
open SingleUnitSwitch (G)
open SingleUnitShort (C short)
open SingleUnitSelect (ordinary selected land)

theorem atK (d : Layout b) (x : T 1) :
    Conv (G s (Initial d x) ⬝ k) (recvr s ⬝ Initial d x) := by
  obtain ⟨t,e,h⟩ := short d x
  apply (h k).trans
  exact (lift (k_two _ _) _).trans (skip (recvr s) e [Initial d x])

theorem atH (d : Layout b) (x p : T 1) :
    Conv (G s (Initial d x) ⬝ H d p) (recvr s ⬝ Initial d x) := by
  obtain ⟨t,e,h⟩ := short d x
  let l := sh d p ++ (Y d x::(t++[Initial d x]))
  have u : HTable b l := hMore (hitsH d p) _
  have a : Last l (Initial d x) := SingleSpot.keep _ (SingleSpot.keepOne _ ⟨t,rfl⟩)
  have v : l.length=N b+P s+1 := by
    have := three b.c
    unfold l;rw [List.length_append,List.length_cons,List.length_append,sizeH,e,
      List.length_cons,List.length_nil];omega
  have m := bounds b
  have g := SingleBlankTrigger.range s
  apply ((h (H d p)).trans (SingleList.take (writesH d p (C s)) (Y d x::(t++[Initial d x])))).trans
  exact land (l := l) b.c (ordinary b.c) (during u) (lowH u) a (places b.c).2.1
    (by unfold Z Hpos at *;omega)

theorem atU (d : Layout b) (x : T 1) :
    Conv (G s (Initial d x) ⬝ U s) (recvr s ⬝ Initial d x) := by
  obtain ⟨t,e,h⟩ := short d x
  have r := three b.c
  have g := SingleBlankTrigger.range s
  obtain ⟨y,l,rfl⟩ := SingleDeck.nonempty (l := t) (by omega)
  rw [List.length_cons] at e
  have u : Conv (spell (C s) y s.w) (pad (I s) (recvr s)) := by
    unfold C
    rw [show P s-1 = rank s+I s by unfold I;omega,SingleLength.pad_add]
    exact SingleSoleFire.fix b.c.d _ _
  let t := sy d x++(C s::(l++[Initial d x]))
  have f : Conv (G s (Initial d x) ⬝ U s) (app (pad (I s) (recvr s)) t) := by
    have m := (fire b.c.d (C s) (Y d x) y).trans
      (.ap ((Conv.ap (.refl _) u).trans (writesY d x _)) (.refl _))
    unfold t
    rw [append]
    exact (h (U s)).trans (lift m (l++[Initial d x]))
  have v : t.length=N b+P s := by
    unfold t;rw [List.length_append,List.length_cons,List.length_append,sizeY,
      List.length_cons,List.length_nil];omega
  have m := bounds b
  have a : Last t (Initial d x) := SingleSpot.keep _ (SingleSpot.keepOne _ ⟨l,rfl⟩)
  have w : YTable b t := yMore (hitsY d x) _
  obtain ⟨_,i,j⟩ := selected w
  exact f.trans (land b.c j i (lowY w) a (places b.c).1 (by unfold Z Ypos at *;omega))

end FrontierResearch.SingleUnitShortReset
