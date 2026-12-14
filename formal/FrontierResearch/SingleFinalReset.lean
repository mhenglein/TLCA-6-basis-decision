import FrontierResearch.SingleFinalLayout

/-! The two controls select consecutive entries and both leave the original state. -/
namespace FrontierResearch.SingleFinalReset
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

theorem bound (v : Layout d l) (q : Used s j) :
    4 ≤ j ∧ j+2 ≤ d.n := by
  have a := d.big
  have b := d.room
  have c := v.room
  have m := M3 d
  have h := q.2
  have f := SingleFinalWidth.minShape s q.1
  constructor <;> omega

theorem recover (v : Layout d l) (b : t.length=d.n) {u : Terms} (g : t=l++u)
    (w : Writes f t) (q : Used s j) (x : T 1) : Reset (U s ⬝ f) (stop s j) x := by
  obtain ⟨r,h,last,p⟩ := place d w (pad (j-2) k) x
  obtain ⟨m,n⟩ := bound v q
  have lo := M3 d
  have s' : Hit t (j-2) (short d j) := by
    rw [g]
    exact SingleSpot.right _ (SingleFinalLayout.positions v q).1
  obtain ⟨a,e⟩ := SingleSpot.right r s'
  have y := congrArg List.length e
  rw [List.length_drop,List.length_append,List.length_cons,b] at y
  obtain ⟨z,a,rfl⟩ := SingleDeck.nonempty (l := a) (by omega)
  rw [List.length_cons] at y
  have i := SingleSpot.after (SingleSpot.keep t last) (n := j-2) (by rw [List.length_append,b];omega)
  rw [e] at i
  have r' := SingleSpot.lastOne (SingleSpot.lastOne i (by rw [List.length_cons];omega)) (by omega)
  have u' := SingleDeck.discard k (t++r) (d := j-2) (by rw [List.length_append,b];omega)
  rw [e,app,app] at u'
  exact p.trans (u'.trans ((lift (k_two _ _) _).trans (SingleSpot.leave r' (by omega))))

theorem forward (v : Layout d l) (b : t.length=d.n) {u : Terms} (g : t=l++u)
    (w : Writes f t) (q : Used s j) (y x : T 1) : Reset (U s ⬝ f) (pass s j y) x := by
  obtain ⟨r,h,last,p⟩ := place d w (pad (j-1) (U s ⬝ y)) x
  obtain ⟨m,n⟩ := bound v q
  have lo := M3 d
  have s' : Hit t (j-1) (long d j) := by
    rw [g]
    exact SingleSpot.right _ (SingleFinalLayout.positions v q).2
  obtain ⟨a,e⟩ := SingleSpot.right r s'
  have z := congrArg List.length e
  rw [List.length_drop,List.length_append,List.length_cons,b] at z
  obtain ⟨p',a,rfl⟩ := SingleDeck.nonempty (l := a) (by omega)
  rw [List.length_cons] at z
  have i := SingleSpot.after (SingleSpot.keep t last) (n := j-1) (by rw [List.length_append,b];omega)
  rw [e] at i
  have r' := SingleSpot.lastOne (SingleSpot.lastOne i (by rw [List.length_cons];omega)) (by omega)
  have u' := SingleDeck.discard (U s ⬝ y) (t++r) (d := j-1) (by rw [List.length_append,b];omega)
  rw [e,app] at u'
  refine p.trans (u'.trans ((SingleWordList.go s y (long d j) p' a).trans ?_))
  exact SingleSpot.leave (SingleSpot.keep _ r') (by rw [List.length_append,len];omega)

theorem stable (v : Layout d l) (b : t.length=d.n) {u : Terms} (g : t=l++u)
    (w : Writes f t) : Stable s (U s ⬝ f) := by
  have h := SingleFinalLayout.marks v g b
  exact ⟨SingleRackSelect.constK h w,SingleRackReturn.uu h w,
    fun j => recover v b g w j,fun j => forward v b g w j⟩

end FrontierResearch.SingleFinalReset
