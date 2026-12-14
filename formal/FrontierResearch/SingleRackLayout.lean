import FrontierResearch.SingleRackTuning
import FrontierResearch.SingleRackReturn

/-! Place all eight prescribed entries at disjoint positions in the first list. -/
namespace FrontierResearch.SingleRackLayout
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

open SingleSeries (old_pad)
def u (s : Spec) := 2*M s+6
def space (s : Spec) := u s+B s+2

structure Plan (s : Spec) where
  e : End s
  h : Nat
  room : space s ≤ h

def config (b : Plan s) : Config s where
  v := b.e.v
  two := b.e.two
  u := u s
  h := b.h
  n := J s*b.h+D s+B s
  lo := Nat.le_refl _
  room := by have := b.room;unfold space at *;omega
  big := by
    have h : b.h ≤ J s*b.h := Nat.le_mul_of_pos_left _ (positive _)
    omega

variable {b : Plan s}

def entry (b : Plan s) (i : Nat) : T 1 :=
  let d := config b
  if i≤1 then c d else if i=2 then zero d else
  if i=M s then output d b.e.b.j else
  if i=u s-M s-1 ∨ i=u s-M s then alpha d else
  if i=u s-1 then atU d else
  if i=u s+B s-1 then late d else k

theorem oldEntry (b : Plan s) (i : Nat) : Good s (entry b i) := by
  unfold entry
  dsimp only
  split
  · exact goodC _
  split
  · exact old_pad _ (old_u _)
  split
  · exact old_pad _ (old_u _)
  split
  · exact old_pad _ (old_u _)
  split
  · exact old_pad _ (old_u _)
  split
  · exact old_pad _ (old_u _)
  exact old_k _

structure Layout (b : Plan s) (l : Terms) : Prop where
  length : l.length=b.h
  start : ∃ r, l = c (config b) :: c (config b) :: zero (config b) :: r
  atY : Hit l (M s) (output (config b) b.e.b.j)
  early : Hit l (u s-M s-1) (alpha (config b))
  next : Hit l (u s-M s) (alpha (config b))
  pick : Hit l (u s-1) (atU (config b))
  atV : Hit l (u s+B s-1) (late (config b))

theorem layout (h : l.length=b.h) (v : ∀ i, i < space s → Hit l i (entry b i)) : Layout b l := by
  have m := M3 (config b)
  have j : 4 ≤ B s := by unfold B R;omega
  have q : u s = 2*M s+6 := rfl
  refine ⟨h,firstThree (v 0 (by unfold space;omega)) (v 1 (by unfold space;omega))
    (v 2 (by unfold space;omega)),?_,?_,?_,?_,?_⟩
  all_goals
    refine (show ∀ i x, i < space s → entry b i=x → Hit l i x from
      fun i x hi hv => hv ▸ v i hi) _ _ (by unfold space;omega) ?_
    unfold entry
    dsimp only
    simp (disch := omega) only [if_true,true_or,or_true,if_neg]

theorem choose (e : End s) :
    ∃ b : Plan s, ∃ a l, Good s a ∧ Writes a l ∧ Layout b l := by
  obtain ⟨i,r⟩ := SingleRackPrescribe.prescribe e.v e.last (space s)
  let b : Plan s := ⟨e,space s+i,Nat.le_add_right _ _⟩
  obtain ⟨l,h,o,v⟩ := program s (space s) (entry b) (oldEntry b)
  obtain ⟨a,t,j,w,q⟩ := r l h o
  exact ⟨b,a,l++t,j,q,layout (by rw [List.length_append,h,w])
    (fun i g => SingleSpot.right _ (v i g))⟩

end FrontierResearch.SingleRackLayout
