import FrontierResearch.SingleDualReturn

/-! On a leading copy of either program the three types of control all select the sixtieth entry and erase its successor. -/
namespace FrontierResearch.SingleDualControl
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

open SingleDualPair (Atom Main extra longer pair)
variable {i : Bool}

open SingleDualState (headAt E State G start)

open SingleDualReturn (suffix width back endE returnAt land)
open SingleDualFlow (Coef)
open SingleDualShift (Shift act)
open SingleDualSize (wide)

theorem three (h : Hit l 0 a) (u : Hit l 1 p) (v : Hit l 2 x) :
    ∃ t, l=a::p::x::t := by
  obtain ⟨r,rfl⟩ := SingleDualList.head h
  obtain ⟨t,rfl⟩ := SingleDualList.head (l := r) u
  obtain ⟨q,rfl⟩ := SingleDualList.head (l := t) v
  exact ⟨_,rfl⟩

theorem fromK (c : Case s) (h : Hit l 0 (U s ⬝ a)) (u : Hit l 1 p)
    (v : Hit l 2 k) (m : 4 ≤ l.length) : Shift (app k l) l 4 1 a := by
  obtain ⟨t,rfl⟩ := three h u v
  simp only [List.length_cons] at m
  obtain ⟨y,t,rfl⟩ := SingleDeck.nonempty (l := t) (by omega)
  refine ⟨[a],rfl,?_⟩
  exact lift ((lift (k_two _ _) [k,y]).trans
    ((fire c a k y).trans (.ap (k_two _ _) (.refl _)))) t

theorem fromU (c : Case s) (h : Hit l 0 a) (u : Hit l 1 p) (v : Hit l 2 x) :
    Shift (app (U s) l) l 3 3 p := by
  obtain ⟨t,rfl⟩ := three h u v
  exact ⟨[a,spell a x s.w,a],rfl,lift (fire c a p x) t⟩

theorem fromH (c : Case s) (h : Hit l 0 (U s ⬝ a)) (p q : T 1) :
    Shift (app (H s p q) l) l 1 (sizeH s+1) p := by
  obtain ⟨t,rfl⟩ := SingleDualList.head h
  obtain ⟨r,e,v⟩ := fixed c p q
  rw [List.cons_append] at e v
  have m := (low c).1
  rw [List.length_cons] at e
  obtain ⟨y,r',u⟩ := SingleDeck.nonempty (l := r++[q]) (by omega)
  rw [u,List.length_cons] at e
  have g := v (U s ⬝ a)
  rw [u] at g
  refine ⟨[a,spell a y s.w,a]++r',?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil];omega
  rw [append]
  exact lift (g.trans (SingleList.take (fire c a p y) r')) t

structure Pattern (s : Spec) (l : Terms) (j : Nat) : Prop where
  head : Hit l 0 (U s ⬝ pad j k)
  next : Hit l 1 second
  third : Hit l 2 k
  target : Hit l (j+3) (pad (54-j) k)
  range : 1 ≤ j ∧ j ≤ 54

theorem reach (c : Case s) (r : Pattern s l j) (v : Coef s (fixedP s) a)
    (h : Hit l 59 x) (n : 61 ≤ l.length) :
    Conv (app a l) (app x (l.drop 61)) := by
  obtain ⟨m,q⟩ := r.range
  rcases v with rfl|rfl|⟨z,rfl⟩
  · have p := SingleDualShift.act (fromK c r.head r.next r.third (by omega)) r.target
      (by omega) m (by omega)
    have t := pick (SingleSpot.cut h (d := j+3+2) (m := 54-j) (by omega))
      (by rw [List.length_drop];omega)
    rw [List.drop_drop,show j+3+2+(54-j+2)=61 by omega] at t
    exact p.trans t
  · exact SingleDualShift.act (n := 59) (fromU c r.head r.next r.third) h rfl (by decide) n
  exact SingleDualShift.act (n := 59+sizeH s) (fromH c r.head (fixedP s) z) h
    (by omega) (by omega) n

end FrontierResearch.SingleDualControl
