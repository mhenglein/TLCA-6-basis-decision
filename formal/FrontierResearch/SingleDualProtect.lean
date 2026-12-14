import FrontierResearch.SingleDualCalls
import FrontierResearch.SingleDualShift

/-! The two possible beginnings LL and LDL change which selector is used on the list after the first copy. -/
namespace FrontierResearch.SingleDualProtect
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleDualBase
open SingleWordList (H oldH runW)
open SingleLength (Added merge before)
open SingleSeries (old_pad)
open SingleSpot (Hit Last)
variable {w : Word} {a0 : Option Word}

open SingleDualSize (Frame P N Q full offset edge far len0 len1)
variable {b : Frame s}

open SingleDualBuild (Layout)
open SingleDualTable (left right top leftC rightC second back0 back1 fixedP R0 V)
variable {d : Layout b}

open SingleDualValue
open SingleDualList (pick Ends)

open SingleDualShift (over odd late)
open SingleDualSize (wide)

theorem farHit (d : Layout b) (x : T 1) :
    Hit (W0 d x) (far b+1) (pad (full b-far b-3) (U s)) := by
  have e := SingleDualSize.small b
  apply SingleSpot.right
  rcases ends b.d with ⟨_,w,h⟩|⟨_,w,h⟩
  · obtain ⟨t,f,u⟩ := SingleWordList.lastE h (Y d x) (sy d x)
    unfold SY
    rw [f]
    rw [lengthY] at u
    have j : Hit (sy d x) 49 (pad (full b-far b-3) (U s)) := mark d x _ (by decide)
    apply SingleSpot.left _ j
    change t.length+N b=Q b at u
    unfold far;omega
  have r := lengthSY d x
  unfold SY at r ⊢
  rw [h,emit,emit] at r ⊢
  rw [List.length_append,List.length_append,lengthY,List.length_cons,List.length_nil] at r
  have j : Hit (sy d x) 50 (pad (full b-far b-3) (U s)) := mark d x _ (by decide)
  exact SingleSpot.right _ (SingleSpot.left _ j (by unfold far;omega))

theorem hold (d : Layout b) (x : T 1) :
    Conv (app (pad 2 (U s)) (W0 d x)) (U s) := by
  have j := SingleDualSize.small b
  have m := wide b
  have l := b.longA
  have i := lengthW d x
  have k : Hit (sy d x) 3 (pad (far b-1) k) := mark d x _ (by decide)
  have g := over (l := W0 d x) b.d (SingleSpot.right d.a (early (Y d x) s.w k)) (by omega)
  exact late g (farHit d x) (by unfold far;omega) (by unfold far;omega)
    (by rw [lengthW];unfold far full;omega)

theorem afterFirst (d : Layout b) (x : T 1) {r : Terms} (h : SY d x=sy d x++r)
    (v : ∃ q, r=sy d x++q ∨ r=(Y d x)::(sy d x++q)) :
    Conv (app (pad 2 (U s)) (r++d.a)) (U s) := by
  have i := lengthSY d x
  rw [h,List.length_append,lengthY] at i
  have m := wide b
  have q := SingleDualSize.small b
  have l := b.longA
  obtain ⟨t,u⟩ := v
  rcases u with g|g
  · have v : Hit (sy d x) 3 (pad (far b-1) k) := mark d x _ (by decide)
    have b' : Hit r 3 (pad (far b-1) k) := by rw [g];exact SingleSpot.right _ v
    have c := over b.d (SingleSpot.right d.a b') (by rw [List.length_append];omega)
    have e : Hit d.a 49 (pad (b.a-51) (U s)) := d.atA _ (by decide)
    refine late c (SingleSpot.left r e (m := far b+1) (by unfold far;omega))
      (by unfold far;omega) (by unfold far;omega) ?_
    rw [List.length_append,d.lenA]
    unfold far;omega
  · subst r
    rw [List.cons_append]
    let f := (sy d x++t)++d.a
    have n : f.length=full b-N b-1 := by
      rw [List.length_cons] at i
      unfold f full
      rw [List.length_append,d.lenA];omega
    have p {j} {a : T 1} (u : Hit (sy d x) j a) : Hit f j a :=
      SingleSpot.right _ (SingleSpot.right _ u)
    have m2 : Hit (sy d x) 1 second := mark d x _ (by decide)
    have m3 : Hit (sy d x) 2 k := mark d x _ (by decide)
    have m63 : Hit (sy d x) 62 (pad (full b-N b-65) (U s)) := mark d x _ (by decide)
    have s' := odd b.d (p m2) (p m3) (by omega) (Y d x)
    exact late s' (p m63) (by decide) (by decide) (by omega)

theorem LW (d : Layout b) (x : T 1) : Conv (app d.L (W0 d x)) (U s) := by
  have h : Conv (app d.L (sy d x)) (pad 2 (U s)) :=
    (writesY d x d.L).symm.trans (SingleDualCalls.YL d x)
  obtain ⟨t,g⟩ := SingleRackConfig.twoLists b.d.b (counts b.d).1 (Y d x) (sy d x)
  have p : ∃ r, SY d x=sy d x++r ∧ (∃ q, r=sy d x++q ∨ r=Y d x::(sy d x++q)) := by
    rcases g with g|g
    · rw [List.append_assoc] at g
      exact ⟨_,g,t,.inl rfl⟩
    · simp only [List.append_assoc,List.singleton_append] at g
      exact ⟨_,g,t,.inr rfl⟩
  obtain ⟨r,e,u⟩ := p
  rw [W0,e,List.append_assoc,append]
  exact (lift h _).trans (afterFirst d x e u)

end FrontierResearch.SingleDualProtect
