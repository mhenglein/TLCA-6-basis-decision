import FrontierResearch.SingleRackSelect

/-! When the first control is U, both U and K may follow it. The second occurrence of the list can shift by one. -/
namespace FrontierResearch.SingleRackReturn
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
open SingleSpot (Hit Last)
variable {d : Config s}

open SingleRackSelect (select)
open SingleWordList (step go read last)
open SingleAdjacent (Back Reset)

theorem input {third : T 1} (v : Marks d t third) (w : Writes f t) (x : T 1) :
    ∃ r : Terms, r.length=width d ∧ Last r f ∧
      (∃ q, r = c d :: c d :: third :: q) ∧ Hit r (d.n+d.u-M s) (alpha d) ∧
      Conv (U s ⬝ f ⬝ U s ⬝ x) (app x r) := by
  let q := f :: spell f f s.w :: copies f (R s+s.r)
  let a := emit f t s.w
  have endQ : Last q f := SingleSpot.keepOne _
    (SingleSpot.keepOne _ (SingleSpot.many _ (by unfold R;omega)))
  refine ⟨a++q,?_,SingleSpot.keep _ endQ,?_,SingleSpot.right _ ?_,?_⟩
  · have := d.v.one
    simp only [List.length_append,q,List.length_cons,size,a,sizeE,v.size,SingleRackConfig.width,J,D,B,M,R]
    omega
  · obtain ⟨r,h⟩ := SingleWordList.firstE f t s.w
    obtain ⟨_,e⟩ := v.start
    unfold a
    rw [h,e]
    exact ⟨_,rfl⟩
  · obtain ⟨r,h⟩ := twoLists d.v.balance (SingleOneTail.count d.v.hasD d.v.route).1 f t
    have := d.lo
    unfold a
    rcases h with h|h
    · rw [h]
      exact SingleSpot.right _ (SingleSpot.left _ v.next (by rw [v.size];omega))
    · rw [h]
      exact SingleSpot.right _ (SingleSpot.left _ v.early (by
        rw [List.length_append,v.size,List.length_cons,List.length_nil];omega))
  have h := SingleOneLayer.call d.v.one f x
  rw [← repeated] at h
  exact h.trans (SingleList.take (read w x s.w) q)

theorem begin {third : T 1} (v : Marks d t third) (w : Writes f t) (x : T 1) :
    ∃ q : Terms, q.length+3=width d ∧ Last q f ∧
      Hit q (d.n+d.u-M s-3) (alpha d) ∧
      Conv (U s ⬝ f ⬝ U s ⬝ x) (app (x ⬝ c d ⬝ c d ⬝ third) q) := by
  obtain ⟨r,b,e,⟨q,rfl⟩,i,g⟩ := input v w x
  have := high d
  have := d.big
  have := d.room
  have := d.lo
  rw [List.length_cons,List.length_cons,List.length_cons] at b
  rw [show d.n+d.u-M s=d.n+d.u-M s-3+3 by omega] at i
  exact ⟨q,b,SingleSpot.after (n := 3) e (by
    rw [List.length_cons,List.length_cons,List.length_cons];omega),i,g⟩

theorem uk (v : Marks d t) (w : Writes f t) : Reset (U s ⬝ f) (U s) k := by
  obtain ⟨q,b,e,_,g⟩ := begin v w k
  have := high d
  have := d.big
  have := d.room
  have := d.lo
  obtain ⟨y,r,rfl⟩ := SingleDeck.nonempty (l := q) (by omega)
  rw [List.length_cons] at b
  refine g.trans ((lift (.ap (k_two _ _) (.refl _)) _).trans ((go s (Q d) (zero d) y r).trans ?_))
  exact SingleSpot.leave (SingleSpot.keep _ (SingleSpot.lastOne e (by omega)))
    (by rw [List.length_append,len];omega)

theorem uu {third : T 1} (v : Marks d t third) (w : Writes f t) : Reset (U s ⬝ f) (U s) (U s) := by
  obtain ⟨q,b,e,i,g⟩ := begin v w (U s)
  have := high d
  have := d.big
  have := d.room
  have := d.lo
  have m := M3 d
  let l := slots s (c d) third
  have j : l.length=M s+1 := len _ _ _
  have h : Hit l 0 (c d) := by
    unfold l slots
    rw [d.v.one]
    exact ⟨_,rfl⟩
  have u : Hit (l++q) (skipN d) (alpha d) := SingleSpot.left _ i (by rw [j,skipN];omega)
  have o : skipN d+2 < (l++q).length := by rw [skipN,List.length_append,j];omega
  refine g.trans ((SingleList.take (step s _ _ _) q).trans
    ((select d (SingleSpot.right _ h) u (Nat.le_of_lt o)).trans ?_))
  exact SingleSpot.leave (SingleSpot.after (SingleSpot.keep _ e) o)
    (by rw [List.length_drop,List.length_append,j,skipN];omega)

def controls (s : Spec) (i : Nat) :=
  copies (U s) (R s) ++ copies k ((2*i+1)*R s)

theorem resets (v : Marks d t) (w : Writes f t) (i : Nat) :
    Back (U s ⬝ f) (controls s i) := by
  apply SingleAdjacent.test (SingleAdjacent.constant _ (uu v w) (SingleAdjacent.finish (uk v w) _)
    (SingleAdjacent.endSame _ (SingleRackSelect.constK v w _)))
  rw [SingleAdjacent.Even,List.length_append,size,size,Nat.succ_mul (2*i),Nat.mul_assoc]
  omega

end FrontierResearch.SingleRackReturn
