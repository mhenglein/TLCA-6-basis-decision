import FrontierResearch.SingleFinalPeel

/-! Program a single list for all selector widths below the chosen bound, giving slot three to the short control at r=2. -/
namespace FrontierResearch.SingleFinalLayout
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleOneTail (Route term base)
variable {w : Word} {a0 : Option Word}
open SingleFinalWidth (Used cap level scale)
open SingleLength (Added merge)
open SingleFinalFlow (Flow End Stable stop pass join replace ret)
open SingleAdjacent (Reset Back)
open SingleRackConfig (Config Marks c alpha atU M3)
open SingleSpot (Hit Last)
open SingleSeries (old_pad)
open SingleFinalWidth (Shape gap)
variable {d : Config s}

def short (d : Config s) (j : Nat) : T 1 := pad (d.n-j+2*M s-2) (U s)
def long (d : Config s) (j : Nat) : T 1 := pad (d.n-j+3*M s-2) (U s)

def entry (d : Config s) (i : Nat) : T 1 :=
  if i≤1 then c d else
  if i=d.u-M s-1 ∨ i=d.u-M s then alpha d else
  if i=d.u-1 then atU d else
  if Shape s (i+2) then short d (i+2) else long d (i+1)

theorem oldEntry (d : Config s) (i : Nat) : Good s (entry d i) := by
  unfold entry
  split
  · exact SingleRackConfig.goodC _
  split
  · exact old_pad _ (old_u _)
  split
  · exact old_pad _ (old_u _)
  split <;> exact old_pad _ (old_u _)

structure Layout (d : Config s) (l : Terms) : Prop where
  size : l.length=d.h
  length : d.n=J s*d.h+D s+C s+3*R s+1
  room : cap s s.w+2*M s+6 ≤ d.u
  atSlot : ∀ i, i<d.u → Hit l i (entry d i)

theorem start (v : Layout d l) :
    ∃ t, l=c d :: c d :: entry d 2 :: t :=
  SingleRackConfig.firstThree (v.atSlot 0 (by have := d.lo;omega))
    (v.atSlot 1 (by have := d.lo;omega)) (v.atSlot 2 (by have := d.lo;omega))

theorem marks (v : Layout d l) {r : Terms} (e : t=l++r) (b : t.length=d.n) :
    Marks d t (entry d 2) := by
  have m := M3 d
  have := d.lo
  refine SingleRackConfig.marked e b (start v) ?_ ?_ ?_
  all_goals
    refine (show ∀ i x, i<d.u → entry d i=x → Hit l i x from
      fun i x hi hv => hv ▸ v.atSlot i hi) _ _ (by omega) ?_
    unfold entry
    simp (disch := omega) only [if_true,true_or,or_true,if_neg]

theorem positions (v : Layout d l) (q : Used s j) :
    Hit l (j-2) (short d j) ∧ Hit l (j-1) (long d j) := by
  have m := M3 d
  have h := v.room
  have b := q.2
  have n := SingleFinalWidth.minShape s q.1
  constructor
  · have t := v.atSlot (j-2) (by omega)
    unfold entry at t
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),show j-2+2=j by omega,if_pos q.1] at t
    exact t
  have t := v.atSlot (j-1) (by omega)
  have f : ¬ Shape s (j-1+2) := by
    intro u
    have := gap d.v q.1 u (by omega)
    omega
  unfold entry at t
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg f,show j-1+1=j by omega] at t
  exact t

theorem choose (e : End s) :
    ∃ d : Config s, ∃ a l, Good s a ∧ Writes a l ∧ Layout d l := by
  let u := cap s s.w+2*M s+6
  obtain ⟨i,r⟩ := SingleRackPrescribe.untriggered e.v e.last u
  let h := u+i
  let n := J s*h+D s+C s+3*R s+1
  have q : h+B s ≤ n := by
    have b : h ≤ J s*h := Nat.le_mul_of_pos_left _ (positive _)
    have := e.v.one
    unfold n B M R
    omega
  let d : Config s := ⟨e.v,e.two,u,h,n,by unfold u;omega,Nat.le_add_right _ _,q⟩
  obtain ⟨l,m,o,p⟩ := SingleRackConfig.program s u (entry d) (oldEntry d)
  obtain ⟨a,t,j,w,g⟩ := r l m o
  exact ⟨d,a,l++t,j,g,by rw [List.length_append,m,w],rfl,Nat.le_refl _,
    fun i b => SingleSpot.right _ (p i b)⟩

end FrontierResearch.SingleFinalLayout
