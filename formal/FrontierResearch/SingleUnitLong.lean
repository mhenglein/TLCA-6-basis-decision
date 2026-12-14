import FrontierResearch.SingleUnitShort

/-! The long output starts with the whole word expansion of Y. It still ends in the actual state, and contains the payload at index N minus one. -/
namespace FrontierResearch.SingleUnitLong
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordList (emit sizeE read)
open SingleSoleFire (fire)
open SingleSpot (Hit Last)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitFrame (Frame N Q long)
variable {b : Frame s}
open SingleUnitTable (B recvr start second YTable yMore)
open SingleUnitEntries (firstY nextY thirdY)
open SingleUnitLayout (Layout Y E writesY hitsE sizeX payload)
variable {d : Layout b}
open SingleUnitLetters (atom)
open SingleUnitSwitch (other G)

structure Output (d : Layout b) (x : T 1) (l : Terms) : Prop where
  length : l.length=long b
  table : YTable b l
  tail : Last l (other d x)
  data : Hit l (N b-1) x
  acts : Writes (G s (other d x)) l

theorem otherWrites (d : Layout b) (x : T 1) :
    ∃ v, Writes (other d x) (E d x++[v,Y d x]) := by
  obtain ⟨v,h⟩ := atom b.c (SingleUnitSwitch.endAt s)
  refine ⟨v,fun y => ?_⟩
  rw [append]
  exact (fire b.c.d (Y d x) _ _).trans
    (.ap ((h _).trans (.ap (read (writesY d x) y s.w) (.refl v))) (.refl _))

theorem output (d : Layout b) (x : T 1) : ∃ l, Output d x l := by
  obtain ⟨v,u⟩ := otherWrites d x
  let p := other d x
  let t := E d x++[v,Y d x]
  obtain ⟨r,h⟩ := SingleWordList.firstE p t s.w
  refine ⟨emit p t s.w++[B s,p],?_,?_,?_,?_,?_⟩
  · have g : t.length=Q b+2 := by unfold t;rw [List.length_append,sizeX];rfl
    rw [List.length_append,sizeE,g];rfl
  · rw [h]
    exact yMore (yMore (yMore (hitsE d x) _) _) _
  · exact SingleSpot.keep _ ⟨[B s],rfl⟩
  · rw [h]
    exact SingleSpot.right _ (SingleSpot.right _ (SingleSpot.right _ (payload d x)))
  intro y
  exact (SingleUnitShort.call b.c p y).trans (SingleList.take (read u y s.w) [B s,p])

theorem reset (a : Hit l i (pad j (recvr s))) (e : Last l z) (r : i+2+j+1=l.length) :
    Conv (app (pad i k) l) (recvr s ⬝ z) :=
  SingleDualList.useLast a (t := [z]) e r

theorem starts (h : Output d x l) :
    ∃ t, l=k::second s::start s::t :=
  SingleRackConfig.firstThree (firstY h.table) (nextY h.table) (thirdY h.table)

end FrontierResearch.SingleUnitLong
