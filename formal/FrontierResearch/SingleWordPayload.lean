import FrontierResearch.SingleWordConfig

/-! The state is U applied to an appender containing the current payload. Two distinct occurrences of its programmed prefix are used in the returns. -/
namespace FrontierResearch.SingleWordPayload
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWordPhase (phase)
open SingleWordAdjust (P adjust)
open SingleWordConfig
open SingleSpot (Hit Last)
variable {s : Spec} {a z x : T 1} {l t : Terms} {d : Config s}

def dataList (s : Spec) (a : T 1) (l : Terms) (z : T 1) :=
  emit a l s.w ++ slots s z a ++ copies a s.r

def value (d : Config s) (a z : T 1) :=
  spell (U s ⬝ a) (phase s (P d.b) (pad ((d.v.d+1)*(2*d.b.n+1)) (U s ⬝ z))) s.w

theorem writes (d : Config s) (h : Writes a l) (z : T 1) :
    Writes (value d a z) (dataList s a l z) := by
  intro x
  obtain ⟨r,b,g⟩ := endStock d.v.wide (show s.w = .L _ from d.v.ends) a x
  have f := adjust d.b (U s ⬝ z) r (by unfold SingleWordAdjust.extra;omega)
  have m := g (phase s (P d.b) (pad ((d.v.d+1)*(2*d.b.n+1)) (U s ⬝ z)))
  rw [append,R,first,app,app] at m
  rw [dataList,append,append]
  exact m.trans (lift ((Conv.ap (.ap f (.refl _)) (.refl _)).trans
    ((step s z _ _).trans (lift (read h _ _) _))) _)

theorem length (v : Layout d l) (a z : T 1) : (dataList s a l z).length=N d := by
  rw [dataList,List.length_append,List.length_append,sizeE,len,size,v.length,N,J,D,B,R];omega

theorem initial (s : Spec) (l : Terms) (a z : T 1) :
    ∃ r, dataList s a l z = l ++ r := by
  obtain ⟨r,f⟩ := firstE a l s.w
  rw [dataList,f,List.append_assoc,List.append_assoc]
  exact ⟨_,rfl⟩

theorem begins (v : Layout d l) (a z : T 1) :
    ∃ r, dataList s a l z = c d :: c d :: e d :: r := by
  obtain ⟨t,f⟩ := initial s l a z
  obtain ⟨r,h⟩ := v.start
  rw [f,h]
  exact ⟨_,rfl⟩

theorem firstHit (s : Spec) (a z : T 1) (h : Hit l i x) :
    Hit (dataList s a l z) i x := by
  obtain ⟨t,f⟩ := initial s l a z
  rw [f]
  exact SingleSpot.right _ h

theorem lateHit (v : Layout d l) (a z : T 1) :
    Hit (dataList s a l z) (N d-d.h+(M s+1)) (late d) := by
  obtain ⟨t,f,b⟩ := lastE (show s.w = .L _ from d.v.ends) a l
  rw [dataList,f]
  refine SingleSpot.right _ (SingleSpot.right _ (SingleSpot.left _ v.atV ?_))
  rw [v.length] at b
  unfold N
  omega

theorem enter (d : Config s) (f p x : T 1) : ∃ t : Terms,
    t.length+1=2*M s ∧ Last t f ∧
    Conv (U s ⬝ f ⬝ (U s ⬝ p) ⬝ x) (app (f ⬝ p) t) := by
  let r := copies f (s.m-2) ++ spell f x s.w :: copies f (R s)
  have e : slots s f x = f :: f :: r := start d.v.wide _ _
  have l := len s f x
  have m := last s f x
  have n := M3 d
  rw [e,List.length_cons,List.length_cons] at l
  rw [e] at m
  have b := step s f (U s ⬝ p) x
  rw [e] at b
  have u := b.trans (go s p f f r)
  have i := len s p f
  rw [slots,SingleDeck.once _ (show 1 ≤ s.m by have := d.v.wide;omega),
    List.cons_append,List.cons_append,app] at u
  rw [slots,SingleDeck.once _ (show 1 ≤ s.m by have := d.v.wide;omega),
    List.cons_append,List.length_cons] at i
  refine ⟨_,?_,?_,u⟩
  · rw [List.length_append];omega
  · exact SingleSpot.keep _ (SingleSpot.lastOne
      (SingleSpot.lastOne m (by rw [List.length_cons];omega)) (by omega))

theorem place (d : Config s) {f} (h : Writes f t) (p x : T 1) : ∃ r : Terms,
    r.length+1=2*M s ∧ Last r f ∧ Conv (U s ⬝ f ⬝ (U s ⬝ p) ⬝ x) (app p (t ++ r)) := by
  obtain ⟨r,b,q,g⟩ := enter d f p x
  exact ⟨r,b,q,g.trans (SingleList.take (h _) _)⟩

end FrontierResearch.SingleWordPayload
