import FrontierResearch.SingleUnitLong

/-! On the long output K, U and every H return the receiver on that state. The exit control instead selects the payload. -/
namespace FrontierResearch.SingleUnitLongReset
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleSoleFire (fire)
open SingleLength (Added before)
open SingleSpot (Last)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (bp bpAct)
open SingleUnitFrame (Frame A Z N long cost bounds)
variable {b : Frame s}
open SingleUnitTable (recvr start second HTable hMore)
open SingleUnitEntries (firstY thirdY forK forU firstH forH)
open SingleUnitLayout (Layout H sh writesH sizeH hitsH)
variable {d : Layout b}
open SingleUnitSwitch (other G)
open SingleUnitLong (Output reset starts)
open SingleDualList (pick)
open SingleSpot (cut after)

theorem atK (h : Output d x l) :
    Conv (G s (other d x) ⬝ k) (recvr s ⬝ other d x) := by
  have m := bounds b
  have e := h.length
  unfold Z at m
  have f := (pick (firstY h.table) (by omega)).trans
    (pick (cut (thirdY h.table) (d := 2) (m := 0) rfl) (by rw [List.length_drop];omega))
  rw [List.drop_drop] at f
  apply (h.acts k).trans
  apply f.trans
  exact reset (cut (forK h.table) (by omega)) (after h.tail (by omega))
    (by rw [List.length_drop];omega)

theorem atU (h : Output d x l) :
    Conv (G s (other d x) ⬝ U s) (recvr s ⬝ other d x) := by
  have m := bounds b
  have e := h.length
  have r : Conv (U s ⬝ k ⬝ second s ⬝ start s) (pad (Z s-3) k) := by
    apply (fire b.c.d _ _ _).trans
    exact SingleSpot.extra (l := [spell k (start s) s.w,k])
      (by rw [List.length_cons,List.length_cons,List.length_nil];unfold Z;omega)
  have f : Conv (app (U s) l) (app (pad (Z s-3) k) (l.drop 3)) := by
    obtain ⟨_,v⟩ := starts h
    rw [v];exact lift r _
  exact (h.acts _).trans (f.trans (reset
    (cut (forU h.table) (m := Z s-3) (by unfold Z;omega))
    (after h.tail (by omega)) (by rw [List.length_drop];unfold Z at *;omega)))

theorem atH (h : Output d x l) (p : T 1) :
    Conv (G s (other d x) ⬝ H d p) (recvr s ⬝ other d x) := by
  let t := sh d p++l.drop 1
  have m := bounds b
  have e := h.length
  have n : t.length=N b+long b-1 := by
    unfold t;rw [List.length_append,sizeH,List.length_drop,e];omega
  have y : HTable b t := hMore (hitsH d p) _
  have v : Last t (other d x) := SingleSpot.keep _ (after h.tail (by omega))
  have f : Conv (app (H d p) l) (app k t) := by
    obtain ⟨_,u⟩ := starts h
    unfold t;rw [u];exact SingleList.take (writesH d p k) _
  unfold Z at m
  apply ((h.acts _).trans f).trans
  apply (pick (firstH y) (by omega)).trans
  exact reset (cut (forH y) (m := A s) (by omega)) (after v (by omega))
    (by rw [List.length_drop];omega)

def gate (b : Frame s) := bp s (pad (N b-3) k)

theorem exit (h : Output d x l) : Added x (cost b) (G s (other d x) ⬝ gate b) := by
  have m := bounds b
  have e := h.length
  have f : Conv (app (gate b) l) (app (pad (N b-3) k) (l.drop 2)) := by
    obtain ⟨r,u⟩ := starts h
    rw [u]
    exact lift ((Conv.ap (bpAct b.c _ k) (.refl _)).trans (k_two _ _)) (start s::r)
  unfold Z at m
  have p := pick (cut h.data (d := 2) (m := N b-3) (by omega)) (by rw [List.length_drop];omega)
  apply before _ (((h.acts _).trans f).trans p)
  have r := count x ((l.drop 2).drop (N b-3+2))
  rw [show ((l.drop 2).drop (N b-3+2)).length=cost b by
    rw [List.length_drop,List.length_drop,cost];omega] at r
  exact r

end FrontierResearch.SingleUnitLongReset
