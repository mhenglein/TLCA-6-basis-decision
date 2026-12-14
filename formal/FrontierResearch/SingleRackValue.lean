import FrontierResearch.SingleRackLayout
import FrontierResearch.SingleWordPayload

/-! The stored value appends an operand list with the required first and last occurrences. -/
namespace FrontierResearch.SingleRackValue
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleRackConfig
open SingleRackTuning (End P)
open SingleSpot (Hit Last)
open SingleRackLayout (Plan Layout config u)
open SingleWordPayload (dataList initial firstHit)
open SingleRackSelect (place)
variable {b : Plan s}

open SingleWordList (step read lastE)
open SingleWordPhase (phase)

def value (b : Plan s) (a z : T 1) :=
  spell (U s ⬝ a) (phase s (P b.e.b) (pad ((b.e.v.d+1)*(2*b.e.b.n+1)) (U s ⬝ z))) s.w

theorem writes (b : Plan s) (h : Writes a l) (z : T 1) :
    Writes (value b a z) (dataList s a l z) := by
  intro x
  obtain ⟨r,i,g⟩ := SingleRackStart.tail b.e.v.one b.e.last a x
  have f := b.e.b.exactLength (U s ⬝ z) r (by unfold SingleRackTuning.extra;omega)
  have m := g (phase s (P b.e.b) (pad ((b.e.v.d+1)*(2*b.e.b.n+1)) (U s ⬝ z)))
  rw [append,R,first,app,app] at m
  rw [dataList,append,append]
  exact m.trans (lift ((Conv.ap (.ap f (.refl _)) (.refl _)).trans
    ((step s z _ _).trans (lift (read h _ _) _))) _)

theorem length (v : Layout b l) (a z : T 1) : (dataList s a l z).length=(config b).n := by
  rw [dataList,List.length_append,List.length_append,sizeE,len,size,v.length]
  dsimp only [config,J,D,B,R]
  omega

theorem marks (v : Layout b l) (a z : T 1) : Marks (config b) (dataList s a l z) := by
  obtain ⟨_,e⟩ := initial s l a z
  exact marked e (length v _ _) v.start v.early v.next v.pick

theorem lateHit (v : Layout b l) (a z : T 1) :
    Hit (dataList s a l z) ((config b).n-b.h+u s-1) (late (config b)) := by
  obtain ⟨t,f,m⟩ := lastE b.e.last a l
  rw [dataList,f]
  refine SingleSpot.right _ (SingleSpot.right _ (SingleSpot.left _ v.atV ?_))
  rw [v.length] at m
  have := v.length
  dsimp only [config,SingleRackLayout.u]
  omega

theorem main (v : Layout b l) (h : Writes a l)
    (w : Writes f (dataList s a l z)) (x : T 1) :
    Conv (U s ⬝ f ⬝ (U s ⬝ a) ⬝ x) (U s ⬝ f) := by
  let d := config b
  obtain ⟨r,e,q,g⟩ := place d w a x
  have m := M3 d
  have low := d.big
  have i : u s+B s+2 ≤ b.h := b.room
  have hi : b.h+B s ≤ d.n := low
  have positive : 2 ≤ u s := by unfold SingleRackLayout.u;omega
  let t := dataList s a l z
  have sizeT : t.length=d.n := length v _ _
  obtain ⟨j,a'⟩ : ∃ j, t = c d :: j := by
    obtain ⟨_,u⟩ := (marks v a z).start
    exact ⟨_,u⟩
  have jlen : j.length+1=d.n := by rw [a',List.length_cons] at sizeT;exact sizeT
  have hit : Hit t (d.n-b.h+u s-1) (late d) := lateHit v a z
  rw [a',show d.n-b.h+u s-1=d.n-b.h+u s-2+1 by omega] at hit
  have mid : Hit j (d.n-b.h+u s-2) (late d) := hit
  have skipEq : skipN d=d.n+u s-2 := rfl
  have pos : Hit (l ++ (j ++ r)) (skipN d) (late d) :=
    SingleSpot.left _ (SingleSpot.right _ mid) (by rw [v.length,skipEq];omega)
  have head : Hit l 0 (c d) := by obtain ⟨_,b⟩ := v.start;exact ⟨_,b⟩
  have n : (l ++ (j ++ r)).length = b.h+d.n+2*M s-2 := by
    rw [List.length_append,List.length_append,v.length];omega
  have f' : skipN d+2 < (l ++ (j ++ r)).length := by rw [n];omega
  change Conv _ (app a (t ++ r)) at g
  rw [a',List.cons_append,app] at g
  refine g.trans ((SingleList.take (h _) (j ++ r)).trans
    ((SingleRackSelect.select d (SingleSpot.right _ head) pos (Nat.le_of_lt f')).trans ?_))
  have hn : d.h=b.h := rfl
  exact SingleSpot.leave (SingleSpot.after (SingleSpot.keep l (SingleSpot.keep j q)) f')
    (by rw [List.length_drop,n];omega)

theorem adjust (v : Layout b l) (w : Writes f (dataList s a l z)) (x : T 1) :
    Conv (U s ⬝ f ⬝ (U s ⬝ P b.e.b) ⬝ x) (U s ⬝ f) := by
  let d := config b
  obtain ⟨r,e,q,g⟩ := place d w (P b.e.b) x
  have m := M3 d
  have i := d.big
  have lo := d.lo
  have room := d.room
  let t := dataList s a l z
  have sizeT : t.length=d.n := length v _ _
  have hit : Hit t (M s) (output d b.e.b.j) := firstHit _ _ _ v.atY
  have n : (t++r).length=d.n+2*M s-1 := by rw [List.length_append,sizeT];omega
  obtain ⟨j,h⟩ := SingleSpot.right r hit
  have jl := congrArg List.length h
  rw [List.length_drop,n,List.length_cons] at jl
  have endJ := SingleSpot.after (SingleSpot.keep t q) (n := M s) (by omega)
  rw [h] at endJ
  obtain ⟨p,j,rfl⟩ := SingleDeck.nonempty (l := j) (by omega)
  rw [List.length_cons] at jl
  have f' := SingleSpot.lastOne (SingleSpot.lastOne endJ (by rw [List.length_cons];omega)) (by omega)
  obtain ⟨l',b',c'⟩ := unpack (b.e.b.triggered (output d b.e.b.j) p)
  have s' := SingleDeck.discard b.e.b.q (t++r) (d := M s) (by omega)
  rw [h,app,app] at s'
  refine g.trans (s'.trans ((SingleList.take c' j).trans ?_))
  exact SingleSpot.leave (SingleSpot.keep l' f') (by rw [List.length_append,b'];omega)

end FrontierResearch.SingleRackValue
