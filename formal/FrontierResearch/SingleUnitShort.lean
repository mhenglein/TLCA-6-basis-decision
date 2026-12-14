import FrontierResearch.SingleUnitSwitch

/-! The first entry of the short output reduces to a fixed padded receiver. Its last entry is the initial state. -/
namespace FrontierResearch.SingleUnitShort
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordList (read)
open SingleSoleBase (P)
open SingleSoleFire (fire)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case bpAct)
open SingleUnitFrame (Frame Z Q pre bounds)
variable {b : Frame s}
open SingleUnitTable (q B recvr start second)
open SingleUnitEntries (forC)
open SingleUnitLayout (Layout Y E writesY hitsE sizeX)
variable {d : Layout b}
open SingleUnitStart (Initial)
open SingleUnitSwitch (v0 G)

def C (s : Spec) := pad (P s-1) (recvr s)

theorem call (c : Case s) (p y : T 1) :
    Conv (G s p ⬝ y) (spell p y s.w ⬝ B s ⬝ p) :=
  (fire c.d p (v0 s) y).trans (.ap (bpAct c _ _) (.refl _))

theorem beginAt (d : Layout b) (x : T 1) :
    Conv (app (Initial d x) (blocks (E d x) (b.lead+1))) (C s) := by
  obtain ⟨l,g⟩ := SingleUnitLetters.beginE d x
  let t := start s::(l++blocks (E d x) b.lead)
  have h : blocks (E d x) (b.lead+1)=k::second s::t := by
    rw [front];unfold t;rw [g];rfl
  have a : t.length+2=pre b := by
    have e := width (E d x) (b.lead+1)
    rw [h,List.length_cons,List.length_cons,sizeX] at e
    exact e
  have m : Conv (Initial d x ⬝ k ⬝ second s) (app (second s) (E d x)) :=
    (fire b.c.d (Y d x) k (second s)).trans
      ((k_two _ _).trans (read (writesY d x) _ _))
  have v := SingleSpot.right t (forC (hitsE d x))
  have e : (E d x++t).length=Q b+pre b-2 := by
    rw [List.length_append,sizeX];omega
  have j := bounds b
  rw [h]
  apply (lift m t).trans
  rw [← append]
  exact SingleDualList.useMore v (n := Q b+pre b-Z s-3)
    (by unfold Z at *;omega) rfl

theorem short (d : Layout b) (x : T 1) :
    ∃ t, t.length=P s-1 ∧
      Writes (G s (Initial d x)) (C s :: Y d x :: (t++[Initial d x])) := by
  obtain ⟨t,h,u⟩ := b.front (writesY d x) (B s)
  refine ⟨t,by unfold P J D;omega,fun y => ?_⟩
  have e := (call b.c (Initial d x) y).trans (.ap (u y) (.refl _))
  have v := lift (.ap (.refl y) (beginAt d x)) (Y d x :: t)
  have q := e.trans (.ap v (.refl _))
  rw [app,app,append]
  exact q

end FrontierResearch.SingleUnitShort
