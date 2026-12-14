import FrontierResearch.SingleDualBase

/-! Selection at a zero-based position. The K at the selected entry discards the next entry, preserving any later suffix. -/
namespace FrontierResearch.SingleDualList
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

def Ends (l t : Terms) := ∃ r, l=r++t

theorem ends (l t : Terms) : Ends (l++t) t := ⟨_,rfl⟩

theorem further {u : Terms} (l : Terms) (h : Ends t u) : Ends (l++t) u := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨_,(List.append_assoc l r _).symm⟩

theorem after (h : Ends l t) (g : i+t.length ≤ l.length) : Ends (l.drop i) t := by
  obtain ⟨r,rfl⟩ := h
  rw [List.length_append] at g
  exact ⟨_,List.drop_append_of_le_length (by omega)⟩

theorem finish (v : Ends l t) (h : i+t.length=l.length) :
    Conv (app (pad i x) l) (app x t) := by
  obtain ⟨r,rfl⟩ := v
  rw [List.length_append] at h
  exact skip _ (by omega) _

theorem head (h : Hit l 0 x) : ∃ t, l=x::t := by
  obtain ⟨r,i⟩ := h
  exact ⟨r,i⟩

theorem pick (h : Hit l i x) (b : i+2≤l.length) :
    Conv (app (pad i k) l) (app x (l.drop (i+2))) := by
  have m := SingleDeck.discard k l (d := i) (by omega)
  obtain ⟨r,e⟩ := h
  have q := congrArg List.length e
  rw [List.length_drop,List.length_cons] at q
  obtain ⟨y,t,rfl⟩ := SingleDeck.nonempty (l := r) (by omega)
  rw [← List.drop_drop,e]
  rw [e] at m
  exact m.trans (lift (k_two _ _) _)

theorem useK (h : Hit l i (pad j x)) (b : i+2+j=l.length) :
    Conv (app (pad i k) l) x :=
  (pick h (by omega)).trans (erase _ _ (by rw [List.length_drop];omega))

theorem useMore (h : Hit l i (pad j x)) (b : i+2+n=l.length) (c : n+m=j) :
    Conv (app (pad i k) l) (pad m x) :=
  (pick h (by omega)).trans (SingleSpot.extra (by rw [List.length_drop];omega))

theorem useLast (h : Hit l i (pad j x)) (v : Ends l t) (b : i+2+j+t.length=l.length) :
    Conv (app (pad i k) l) (app x t) :=
  (pick h (by omega)).trans (finish (after v (by omega)) (by rw [List.length_drop];omega))

theorem useAgain (h : Hit l i (pad j k)) (b : Hit l (i+2+j) x)
    (q : i+2+j+2≤l.length) :
    Conv (app (pad i k) l) (app x (l.drop (i+2+j+2))) := by
  have g := pick (SingleSpot.cut b (d := i+2) (m := j) rfl) (by rw [List.length_drop];omega)
  rw [List.drop_drop,← Nat.add_assoc] at g
  exact (pick h (by omega)).trans g

end FrontierResearch.SingleDualList
