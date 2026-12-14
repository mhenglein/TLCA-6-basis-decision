import FrontierResearch.SingleFinalReset

/-! The two control words act on a common stored term. Its list contains the initial program and a later copy of the input. -/
namespace FrontierResearch.SingleFinalValue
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
open SingleFinalLayout (short long Layout)
open SingleRackSelect (place)

open SingleWordList (step read)
open SingleRackStart (slot)

def A (d : Config s) (z : T 1) := pad (d.h+2*M s-2) (U s ⬝ z)
def Y (d : Config s) (z : T 1) := U s ⬝ A d z
def value (d : Config s) (a z : T 1) := U s ⬝ a ⬝ (U s ⬝ Y d z)

theorem expose (v : Layout d l) (w : Writes a l) (z : T 1) :
    Conv (a ⬝ Y d z) (U s ⬝ z) := by
  obtain ⟨t,b⟩ := SingleFinalLayout.start v
  obtain ⟨r,i,_,k⟩ := SingleRackSelect.enter d (A d z) (SingleRackConfig.Q d) (c d)
  have g := w (Y d z)
  rw [b,app,app] at g
  have n := v.size
  rw [b,List.length_cons,List.length_cons,List.length_cons] at n
  let u := SingleRackConfig.Q d
  let t' := SingleFinalLayout.entry d 2 :: t
  refine g.trans ((lift k t').trans ?_)
  change Conv (app (app (A d z) (u :: r)) t') _
  rw [← append]
  exact erase _ _ (by
    rw [List.length_append,List.length_cons,show t'.length=t.length+1 by rfl];omega)

theorem apply (v : Layout d l) (w : Writes a l) (z x : T 1) :
    Conv (value d a z ⬝ x) (app (spell (Y d z) (spell a x s.w) s.w)
      (slots s z (Y d z) ++ copies (Y d z) s.r ++ copies a (R s))) := by
  have t := (slot d.v.one a (U s ⬝ Y d z) x).trans
    (lift (slot d.v.one (Y d z) a (spell a x s.w)) (copies a (R s)))
  rw [R,first,app] at t
  rw [append,append]
  exact t.trans (lift (lift
    ((Conv.ap (.ap (expose v w z) (.refl _)) (.refl _)).trans (step _ _ _ _)) _) _)

structure Stored (d : Config s) (l : Terms) (f z : T 1) : Prop where
  fixed : ∃ t, Writes f t ∧ t.length=d.n ∧ (∃ r, t=l++r) ∧
    ∃ b y : Terms, t = b++z::y ∧ b.length+3*R s+1=d.n ∧ y.length=3*R s

theorem store (e : End s) (v : Layout d l) (w : Writes a l) (z : T 1) :
    Stored d l (value d a z) z := by
  obtain ⟨q,i,h⟩ := SingleRackStart.bare e.v.one e.last (A d z)
  let b := emit a l s.w ++ (q ++ [A d z])
  let y := ((spell z (Y d z) s.w :: copies z (R s)) ++ copies (Y d z) s.r) ++ copies a (R s)
  have m : b.length+3*R s+1=d.n := by
    unfold b
    rw [List.length_append,sizeE,List.length_append,List.length_cons,List.length_nil,v.size,v.length,J,D]
    omega
  have t : y.length=3*R s := by
    simp only [y,List.length_append,List.length_cons,size,R];omega
  refine ⟨b++z::y,?_,?_,?_,b,y,rfl,m,t⟩
  · intro x
    have u := (h (spell a x s.w)).trans (SingleList.take (read w _ _) _)
    have p := apply v w z x
    rw [slots,d.v.one] at p
    exact p.trans (SingleList.take u (z :: y))
  · rw [List.length_append,List.length_cons,t];omega
  obtain ⟨_,h⟩ := SingleWordList.firstE a l s.w
  unfold b
  rw [h,List.append_assoc,List.append_assoc]
  exact ⟨_,rfl⟩

theorem stable (v : Layout d l) (h : Stored d l f z) : Stable s (U s ⬝ f) := by
  obtain ⟨t,w,b,⟨_,u⟩,_⟩ := h.fixed
  exact SingleFinalReset.stable v b u w

end FrontierResearch.SingleFinalValue
