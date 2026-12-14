import FrontierResearch.SingleUnitEntries

/-! Fix the two appender prefixes once. The payloads are free to vary and may include the fresh argument. -/
namespace FrontierResearch.SingleUnitLayout
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good emit sizeE read)
open SingleSoleFire (fire)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitFrame (Frame N Q)
variable {b : Frame s}
open SingleUnitTable (YTable HTable yMore hMore)

structure Layout (b : Frame s) where
  L : T 1
  F : T 1
  oldL : Good s L
  oldF : Good s F
  l : Terms
  t : Terms
  sizeL : l.length=b.h
  sizeF : t.length=b.h
  tableL : YTable b l
  tableF : HTable b t
  actL : Writes L l
  actF : Writes F t

theorem make (b : Frame s) : Nonempty (Layout b) := by
  obtain ⟨L,l,o,u,h,m⟩ := b.fill _ (SingleUnitTable.goodY b)
  obtain ⟨F,t,k,v,j,r⟩ := b.fill _ (SingleUnitTable.goodH b)
  exact ⟨⟨L,F,o,k,l,t,h,j,fun _ e => m _ (Nat.lt_succ_of_le e),
    fun _ e => r _ (Nat.lt_succ_of_le e),u,v⟩⟩

def Y (d : Layout b) (x : T 1) := U s ⬝ d.L ⬝ (U s ⬝ x)
def H (d : Layout b) (x : T 1) := U s ⬝ d.F ⬝ (U s ⬝ x)
def sy (d : Layout b) (x : T 1) := emit d.L d.l s.w ++ [spell x d.L s.w,x]
def sh (d : Layout b) (x : T 1) := emit d.F d.t s.w ++ [spell x d.F s.w,x]
def E (d : Layout b) (x : T 1) := emit (Y d x) (sy d x) s.w

theorem oldH (d : Layout b) (o : Good s x) : Good s (H d x) :=
  old_ap (old_ap (old_u _) d.oldF) (old_ap (old_u _) o)

theorem writesY (d : Layout b) (x : T 1) : Writes (Y d x) (sy d x) :=
  fun y => (fire b.c.d d.L (U s ⬝ x) y).trans ((fire b.c.d x _ _).trans
    (SingleList.take (read d.actL y s.w) [spell x d.L s.w,x]))

theorem sizeY (d : Layout b) (x : T 1) : (sy d x).length=N b := by
  rw [sy,List.length_append,sizeE,d.sizeL];rfl

theorem hitsY (d : Layout b) (x : T 1) : YTable b (sy d x) := by
  obtain ⟨_,e⟩ := SingleWordList.firstE d.L d.l s.w
  rw [sy,e]
  exact yMore (yMore d.tableL _) _

theorem writesH (d : Layout b) (x : T 1) : Writes (H d x) (sh d x) :=
  fun y => (fire b.c.d d.F (U s ⬝ x) y).trans ((fire b.c.d x _ _).trans
    (SingleList.take (read d.actF y s.w) [spell x d.F s.w,x]))

theorem sizeH (d : Layout b) (x : T 1) : (sh d x).length=N b := by
  rw [sh,List.length_append,sizeE,d.sizeF];rfl

theorem hitsH (d : Layout b) (x : T 1) : HTable b (sh d x) := by
  obtain ⟨_,e⟩ := SingleWordList.firstE d.F d.t s.w
  rw [sh,e]
  exact hMore (hMore d.tableF _) _

theorem sizeX (d : Layout b) (x : T 1) : (E d x).length=Q b := by
  rw [E,sizeE,sizeY];rfl

theorem hitsE (d : Layout b) (x : T 1) : YTable b (E d x) := by
  obtain ⟨_,e⟩ := SingleWordList.firstE (Y d x) (sy d x) s.w
  rw [E,e]
  exact yMore (hitsY d x) _

theorem payload (d : Layout b) (x : T 1) : Hit (E d x) (N b-1) x := by
  obtain ⟨_,e⟩ := SingleWordList.firstE (Y d x) (sy d x) s.w
  rw [E,e,sy]
  apply SingleSpot.right
  apply SingleSpot.left _ (SingleSpot.following _ (SingleSpot.head x []))
  rw [sizeE,d.sizeL,N,J,D];omega

end FrontierResearch.SingleUnitLayout
