import FrontierResearch.SingleFinalValue

/-! Any number of inputs can be consumed at a fixed residual count by selecting the stored entry with one more control. -/
namespace FrontierResearch.SingleFinalExit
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

open SingleFinalValue (value store stable Stored)
open SingleLength (before)

def g (d : Config s) : T 1 := U s ⬝ pad (d.n-3*R s-1) k
def debt (s : Spec) (n : Nat) := 5*R s+(R s-2+n)
def Z (d : Config s) (n : Nat) (x : T 1) := pad (debt s n) (spell (g d) x s.w)

theorem extract (h : Stored d l f z) (x : T 1) :
    Added z (5*R s) (U s ⬝ f ⬝ g d ⬝ x) := by
  obtain ⟨t,w,_,_,b,y,rfl,i,a⟩ := h.fixed
  obtain ⟨r,o,_,m⟩ := place d w (pad (d.n-3*R s-1) k) x
  rw [List.append_assoc,List.cons_append] at m
  have hl : b.length=d.n-3*R s-1 := by omega
  have t := m.trans (skip _ hl _)
  have j := d.two
  obtain ⟨p,q,u⟩ := SingleDeck.nonempty (l := y++r) (by rw [List.length_append];omega)
  have ql := congrArg List.length u
  rw [List.length_append,List.length_cons] at ql
  rw [u,app,app] at t
  have f' : q.length=5*R s := by
    have := d.v.one
    unfold R M at *
    omega
  rw [← f']
  exact before (SingleList.count z q) (t.trans (lift (k_two _ _) q))

theorem exit (e : End s) (h : Stored d l f (Z d t.length x)) :
    Added x (C s) (app (U s ⬝ f) (copies (g d) (R s) ++ t)) := by
  have b := d.two
  let q := copies (g d) (R s-2) ++ t
  have a := merge (extract h (g d)) (SingleList.count _ q)
  have m : 5*R s+q.length=debt s t.length := by unfold q debt; rw [List.length_append,size]
  rw [m] at a
  have z := SingleTail.finish a
  obtain ⟨r,i,p⟩ := SingleRackStart.bare e.v.one e.last (pad (d.n-3*R s-1) k)
  have j : (r ++ [pad (d.n-3*R s-1) k]).length=C s := by
    rw [List.length_append,List.length_cons,List.length_nil,i]
  have u : copies (g d) (R s) ++ t = g d :: g d :: q := by
    unfold q
    rw [show R s=R s-2+2 by omega,first,first,List.cons_append,List.cons_append]
    rw [show R s-2+2-2=R s-2 by omega]
  rw [u,app,app,← j]
  exact before (SingleList.count _ _) (z.trans (p x))

theorem construct (e : End s) (v : Layout d l) (o : Good s a) (h : Writes a l) (n : Nat) :
    ∃ p, Good s p ∧ ∀ x, Conv (p ⬝ x) (U s ⬝ value d a (pad (debt s n) x)) := by
  have i := SingleFinalPeel.operations e
  have b : Flow s (fun x => value d a (pad (debt s n) x)) := by
    intro y r
    exact join (join (join (join (SingleFinalPad.padding e (debt s n)) i.1)
      (SingleFinalPad.padding e (d.h+2*M s-2))) i.1) (i.2 o) r
  obtain ⟨p,t,u⟩ := b (old_u _)
  exact ⟨p,t,fun x => u x _ (stable v (store e v h _)) (.refl _)⟩

theorem action (e : End s) (n : Nat) :
    ∃ p, Good s p ∧ SingleNet.Action p n (C s) := by
  obtain ⟨d,a,l,o,h,v⟩ := SingleFinalLayout.choose e
  obtain ⟨p,t,u⟩ := construct e v o h n
  have j : Good s (g d) := old_ap (old_u _) (old_pad _ (old_k _))
  refine ⟨_,allowed j t,?_⟩
  apply SingleList.act
  intro x t b
  subst n
  have s' := (SingleWordList.runW s (g d) p x).trans (lift (u _) _)
  exact before (exit e (store e v h (Z d t.length x))) (SingleList.take s' t)

end FrontierResearch.SingleFinalExit
