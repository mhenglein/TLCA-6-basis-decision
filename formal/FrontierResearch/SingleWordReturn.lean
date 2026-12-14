import FrontierResearch.SingleWordSelector

/-! Bare U and a pair of K's return the same state. The two leading copies and the branch at m=2 matter. -/
namespace FrontierResearch.SingleWordReturn
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWordConfig SingleWordPayload
open SingleSpot (Hit Last)
variable {s : Spec} {d : Config s} {l : Terms} {a z f : T 1}

theorem auxFirst (d : Config s) :
    ∃ t : Terms, t.length+1=width s ∧ Writes (A d) (aux d :: t) := by
  obtain ⟨t,b,w⟩ := writesH d.v.wide (aux d) k
  exact ⟨_,b,w⟩

theorem auxReset (v : Layout d l) (w : Writes f (dataList s a l z)) {r : Terms}
    (b : r.length=B s) (h : Last r f) :
    Conv (app (A d ⬝ f) r) (U s ⬝ f) := by
  obtain ⟨t,e,q⟩ := auxFirst d
  have u := q f
  rw [app] at u
  have m := Nlow d
  have i := Hlow d
  refine (lift u r).trans ?_
  rw [← append]
  refine (SingleList.take (w _) _).trans ?_
  exact SingleSpot.leave (SingleSpot.keep _ (SingleSpot.keep t h)) (by
    rw [List.length_append,length v,List.length_append,b];omega)

theorem enter (d : Config s) (f x : T 1) :
    ∃ r : Terms, r.length+2=2*M s ∧ Last r f ∧
    (3 ≤ s.m → ∃ t, r = copies f (s.m-3) ++ f :: t ∧ t.length=B s ∧ Last t f) ∧
    Conv (U s ⬝ f ⬝ U s ⬝ x) (app (f ⬝ f) r) := by
  have m := M3 d
  have h := d.v.wide
  let t := copies f (s.m-2) ++ spell f x s.w :: copies f (R s)
  have i : slots s f x = f :: f :: t := start h _ _
  have b := len s f x
  have q := last s f x
  have g := step s f (U s) x
  rw [i,List.length_cons,List.length_cons] at b
  rw [i] at q g
  obtain ⟨y,j,e⟩ := SingleDeck.nonempty (l := t) (by omega)
  rw [e,List.length_cons] at b
  rw [e] at q g
  have u := SingleSpot.lastOne (SingleSpot.lastOne (SingleSpot.lastOne q
    (by rw [List.length_cons,List.length_cons];omega)) (by rw [List.length_cons];omega)) (by omega)
  have y' := g.trans (go s f f y j)
  rw [slots,SingleDeck.once _ (show 1 ≤ s.m by omega),List.cons_append,
    List.cons_append,app,List.append_assoc] at y'
  refine ⟨_,?_,SingleSpot.keep _ (SingleSpot.keep _ u),?_,y'⟩
  · simp only [List.length_append,size,List.length_cons,M,R]
    unfold M at b
    omega
  intro n
  refine ⟨f :: ((spell f y s.w :: copies f (R s)) ++ j),?_,?_,SingleSpot.keepOne _ (SingleSpot.keep _ u)⟩
  · rw [show s.m-1=s.m-3+2 by omega,SingleList.split,List.append_assoc]
    rfl
  simp only [List.length_append,size,List.length_cons,B,M,R]
  unfold M at b
  omega

theorem bare (v : Layout d l) (w : Writes f (dataList s a l z)) (x : T 1) :
    Conv (U s ⬝ f ⬝ U s ⬝ x) (U s ⬝ f) := by
  obtain ⟨r,b,q,h,g⟩ := enter d f x
  have m := M3 d
  by_cases e : s.m=2
  · exact g.trans ((lift (SingleWordSelector.small v w e) _).trans (SingleSpot.leave q (by omega)))
  have n : 3 ≤ s.m := by have := d.v.wide;omega
  obtain ⟨t,rfl,i,k⟩ := h n
  exact g.trans ((lift (SingleWordSelector.big v w n) _).trans
    ((skip _ (size f (s.m-3)) _).trans (auxReset v w i k)))

def response (d : Config s) (f : T 1) := if s.m=2 then f else A d

theorem beforeK (v : Layout d l) (w : Writes f (dataList s a l z)) :
    Conv (U s ⬝ f ⬝ k ⬝ k) (app (response d f ⬝ spell f k s.w) (copies f (R s))) := by
  have h := d.v.wide
  have g := step s f k k
  rw [start h,app,app] at g
  refine g.trans ((lift (k_two _ _) _).trans ?_)
  unfold response
  split
  next q => rw [show s.m-2=0 by omega];exact .refl _
  next ne =>
    have n : 3 ≤ s.m := by omega
    rw [show s.m-2=s.m-3+1 by omega,first,List.cons_append,app]
    exact (lift (SingleWordSelector.big v w n) _).trans (skip _ (size _ _) _)

theorem answer (v : Layout d l) (w : Writes f (dataList s a l z)) :
    ∃ t : Terms, t.length= (if s.m=2 then N d else width s) ∧ Writes (response d f) t := by
  unfold response
  split
  · exact ⟨_,length v _ _,w⟩
  obtain ⟨t,e,u⟩ := auxFirst d
  exact ⟨aux d :: t,e,u⟩

theorem reply (v : Layout d l) (w : Writes f (dataList s a l z)) :
    ∃ r : Terms, r.length+3=z0 d ∧ Last r f ∧
      Conv (U s ⬝ f ⬝ k ⬝ k) (app (c d ⬝ e d) r) := by
  obtain ⟨t,m,h⟩ := answer v w
  let u := dataList s a l z
  let q := emit f u s.w
  have g := (beforeK v w).trans (SingleList.take ((h _).trans (SingleList.take (read w _ _) _)) _)
  have b : (q ++ t ++ copies f (R s)).length=z0 d := by
    unfold q u
    rw [List.length_append,List.length_append,sizeE,length v,m,size,z0,J,D];omega
  have r : ∃ r, q ++ t ++ copies f (R s) = c d :: c d :: e d :: r ∧ Last r f := by
    obtain ⟨j,h⟩ := firstE f u s.w
    obtain ⟨r,h'⟩ := begins v a z
    unfold q
    rw [h,List.append_assoc,List.append_assoc]
    change u = _ at h'
    rw [h']
    refine ⟨_,rfl,SingleSpot.keep _ (SingleSpot.keep _ (SingleSpot.keep _ ?_))⟩
    exact SingleSpot.many _ (Nat.succ_pos _)
  obtain ⟨r,e',z'⟩ := r
  change Conv _ (app k (q ++ t ++ copies f (R s))) at g
  rw [e',List.length_cons,List.length_cons,List.length_cons] at b
  rw [e',app,app,app] at g
  exact ⟨r,b,z',g.trans (lift (.ap (k_two _ _) (.refl _)) r)⟩

theorem kk (v : Layout d l) (w : Writes f (dataList s a l z)) :
    Conv (U s ⬝ f ⬝ k ⬝ k) (U s ⬝ f) := by
  obtain ⟨r,b,q,g⟩ := reply v w
  have j := M3 d
  have b4 := B4 d
  have i := Hlow d
  have n := Nlow d
  have count : N d ≤ J s*N d := Nat.le_mul_of_pos_left _ (positive _)
  have t : 2 ≤ r.length := by unfold z0 at b;omega
  obtain ⟨x,l,rfl⟩ := SingleDeck.nonempty (l := r) (by omega)
  rw [List.length_cons] at b t
  have a := SingleSpot.lastOne q (by omega)
  refine g.trans ((go s (Q d) (e d) x l).trans ?_)
  exact SingleSpot.leave (SingleSpot.keep _ a) (by rw [List.length_append,len];omega)

end FrontierResearch.SingleWordReturn
