import FrontierResearch.SingleDualJump

/-! A selector acts after a specified initial part of a list is replaced. The untouched suffix stays indexed in the original list. -/
namespace FrontierResearch.SingleDualShift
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

open SingleDualList (pick)

def Shift (x : T 1) (l : Terms) (i j : Nat) (a : T 1) :=
  ∃ r : Terms, r.length=j ∧ Conv x (app a (r++l.drop i))

theorem act (h : Shift x l i j (pad n k)) (u : Hit l m p) (e : i+n=j+m)
    (a : j≤n) (b : m+2≤l.length) :
    Conv x (app p (l.drop (m+2))) := by
  obtain ⟨r,rfl,g⟩ := h
  have v := SingleSpot.cut u (d := i) (m := n-r.length) (by omega)
  have z := pick (SingleSpot.left r v (m := n) (by omega))
    (by rw [List.length_append,List.length_drop];omega)
  rw [show n+2=r.length+(n+2-r.length) by omega,← List.drop_drop,List.drop_left,
    List.drop_drop,show i+(n+2-r.length)=m+2 by omega] at z
  exact g.trans z

theorem late (h : Shift x l i j (pad n k)) (u : Hit l m (pad f' p)) (e : i+n=j+m)
    (a : j≤n) (b : m+2+f'=l.length) : Conv x p :=
  (act h u e a (by omega)).trans (erase _ _ (by rw [List.length_drop];omega))

theorem over (d : Case s) (v : Hit l 3 x) (m : 5 ≤ l.length) :
    Shift (app (pad 2 (U s)) l) l 5 3 x := by
  obtain ⟨a,b,r,rfl⟩ := SingleDeck.two (l := l) (by omega)
  rw [List.length_cons,List.length_cons] at m
  obtain ⟨c,y,t,rfl⟩ := SingleDeck.two (l := r) (by omega)
  rw [List.length_cons,List.length_cons] at m
  obtain ⟨z,t,rfl⟩ := SingleDeck.nonempty (l := t) (by omega)
  have e : y=x := by
    obtain ⟨r,v⟩ := v
    exact (List.cons.inj (show y::z::t=x::r from v)).1
  subst y
  refine ⟨[c,spell c z s.w,c],rfl,?_⟩
  exact (skip _ (s := [a,b]) rfl _).trans (lift (fire d c x z) t)

theorem odd (d : Case s) (v : Hit t 1 x) (u : Hit t 2 k) (m : 4 ≤ t.length) (y : T 1) :
    Shift (app (pad 2 (U s)) (y::t)) t 4 1 x := by
  obtain ⟨a,b,t,rfl⟩ := SingleDeck.two (l := t) (by omega)
  rw [List.length_cons,List.length_cons] at m
  obtain ⟨c,z,r,rfl⟩ := SingleDeck.two (l := t) (by omega)
  have e : b=x := by
    obtain ⟨w,v⟩ := v
    exact (List.cons.inj (show b::c::z::r=x::w from v)).1
  have f : c=k := by
    obtain ⟨w,u⟩ := u
    exact (List.cons.inj (show c::z::r=k::w from u)).1
  subst b c
  refine ⟨[x],rfl,?_⟩
  have h := (fire d x k z).trans (.ap (k_two _ _) (.refl _))
  exact (skip _ (s := [y,a]) rfl _).trans (lift h r)

end FrontierResearch.SingleDualShift
