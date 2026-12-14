import FrontierResearch.SingleRackValue

/-! Select the stored penultimate value, expose the initial input, and keep an arbitrary later list untouched. -/
namespace FrontierResearch.SingleRackExit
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
open SingleRackTuning (End P)
open SingleSpot (Hit Last)
open SingleRackLayout (Plan Layout config u)
open SingleWordPayload (dataList initial firstHit)
open SingleRackSelect (place)
variable {b : Plan s}

open SingleOneTail (term)
open SingleLength (Added merge before)
open SingleRackLayer (fuel)

def g (b : Plan s) := U s ⬝ pad ((config b).n-B s) (U s ⬝ b.e.arm)

theorem oldG (b : Plan s) : Good s (g b) :=
  old_ap (old_u _) (SingleSeries.old_pad _ (old_ap (old_u _) b.e.old))

theorem fetch (v : Layout b l) (w : Writes f (dataList s a l z)) (y : T 1) :
    Added (z ⬝ b.e.arm) (fuel s) (U s ⬝ f ⬝ g b ⬝ y) := by
  obtain ⟨r,e,_,h⟩ := place (config b) w (pad ((config b).n-B s) (U s ⬝ b.e.arm)) y
  have t : (emit a l s.w).length=(config b).n-B s := by
    rw [sizeE,v.length]
    dsimp only [config,J,D]
    omega
  rw [dataList,List.append_assoc,List.append_assoc] at h
  have u := h.trans (skip _ t _)
  have eq : slots s z a=z :: spell z a s.w :: copies z (R s) := by
    rw [slots,b.e.v.one]
    rfl
  rw [eq,List.cons_append,List.cons_append,app,app] at u
  refine before ?_ u
  let q := copies z (R s) ++ (copies a s.r ++ r)
  have i : fuel s = M s+q.length := by
    unfold fuel B q
    rw [List.length_append,List.length_append,size,size]
    have := b.e.v.one
    unfold M at *
    omega
  rw [i]
  exact merge (SingleOneLoad.first b.e.v.one _ _ _) (SingleList.count _ _)

def debt (b : Plan s) (n : Nat) := b.e.spent+(R s+n-2)-1
def Z (b : Plan s) (n : Nat) (x : T 1) :=
  term s b.e.w (pad (debt b n) (spell (g b) x s.w))

theorem exit (v : Layout b l) (e : 1 ≤ t.length)
    (w : Writes f (dataList s a l (Z b t.length x))) :
    Added x (C s+1) (app (U s ⬝ f) (copies (g b) (R s) ++ t)) := by
  have m := b.e.two
  have i : 1 ≤ (copies (g b) s.r ++ t).length := by rw [List.length_append,size];omega
  obtain ⟨y,l,u⟩ := SingleDeck.nonempty i
  have j := congrArg List.length u
  rw [List.length_append,size,List.length_cons] at j
  have h := merge (b.e.leave _ _ (fetch v w y)) (SingleList.count _ l)
  rw [show b.e.spent+l.length=debt b t.length+1 by unfold debt R;unfold R at m;omega] at h
  obtain ⟨p,q⟩ := SingleLength.strip (SingleLength.cancel _ 1 h)
  rw [R,first,List.cons_append,u,app,app]
  exact before (SingleOneLoad.full b.e.v.one s.w _ x p) (SingleLength.zero q)

end FrontierResearch.SingleRackExit
