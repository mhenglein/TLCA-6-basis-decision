import FrontierResearch.SingleWordReturn

/-! One distinguished coefficient exits the resets by selecting the first two copies of the stored term. Additional supplied arguments cancel a K tower. -/
namespace FrontierResearch.SingleWordExit
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWordConfig SingleWordPayload
open SingleWordPhase (factor)
open SingleWordAdjust (arm)
open SingleLength (Added merge before)
variable {s : Spec} {d : Config s} {a f x z : T 1} {l : Terms}

def g (d : Config s) := U s ⬝ pad (N d-B s) (U s ⬝ arm d.v)
def spent (d : Config s) := B s+3*M s-2+factor d.v

theorem oldG (d : Config s) : Good s (g d) :=
  old_ap (old_u _) (SingleSeries.old_pad _ (old_ap (old_u _) (SingleWordAdjust.oldArm d.v)))

theorem pair (v : Layout d l) (w : Writes f (dataList s a l z)) (x : T 1) :
    Added (z ⬝ arm d.v ⬝ arm d.v) (B s+3*M s-4) (U s ⬝ f ⬝ g d ⬝ x) := by
  obtain ⟨r,b,_,h⟩ := place d w (pad (N d-B s) (U s ⬝ arm d.v)) x
  have y : (emit a l s.w).length=N d-B s := by rw [sizeE,v.length,N,J,D];omega
  rw [dataList,List.append_assoc,List.append_assoc] at h
  have e := h.trans (skip _ y _)
  let t := copies z (s.m-2) ++ spell z a s.w :: copies z (R s)
  have u : slots s z a = z :: z :: t := start d.v.wide _ _
  have j := len s z a
  rw [u,List.length_cons,List.length_cons] at j
  rw [u,List.cons_append,List.cons_append,app,app] at e
  have m := SingleWordStock.pair d.v.wide (arm d.v) z z
  refine before ?_ e
  have i : B s+3*M s-4 =
      SingleWordStock.N s+(t ++ (copies a s.r ++ r)).length := by
    have add : (copies a s.r ++ r).length = s.r + r.length := by rw [List.length_append,size]
    rw [List.length_append,add]
    unfold B M R SingleWordStock.N
    unfold M at b j
    omega
  rw [i]
  exact merge m (SingleList.count _ _)

theorem action (v : Layout d l)
    (w : Writes f (dataList s a l (iter (U s) x d.v.j))) (y : T 1) :
    Added x (spent d) (U s ⬝ f ⬝ g d ⬝ y) := by
  have h := M3 d
  have b := B4 d
  rw [show spent d = 2+factor d.v+(B s+3*M s-4) by unfold spent;omega]
  exact merge (SingleWordStock.powers d.v.wide x (U s) d.v.j) (pair v w y)

def debt (d : Config s) (n : Nat) := spent d+(R s+n-2)-1
def Z (d : Config s) (n : Nat) (x : T 1) :=
  iter (U s) (pad (debt d n) (spell (g d) x s.w)) d.v.j

theorem exit (v : Layout d l) {t : Terms} (e : 1 ≤ t.length)
    (w : Writes f (dataList s a l (Z d t.length x))) :
    Added x (C s) (app (U s ⬝ f) (copies (g d) (R s) ++ t)) := by
  have m := M3 d
  have b := B4 d
  have r : 1 ≤ R s := Nat.succ_pos _
  have i : 1 ≤ (copies (g d) s.r ++ t).length := by rw [List.length_append,size];omega
  obtain ⟨y,l,u⟩ := SingleDeck.nonempty i
  have j := congrArg List.length u
  rw [List.length_append,size,List.length_cons] at j
  have h := merge (action v w y) (SingleList.count _ l)
  rw [show spent d+l.length=debt d t.length+1 by unfold debt spent R;omega] at h
  obtain ⟨p,q⟩ := SingleLength.strip (SingleLength.cancel _ 1 h)
  rw [R,first,List.cons_append,u,app,app]
  exact before (SingleWordLoad.stock d.v.wide s.w x _ p) (SingleLength.zero q)

end FrontierResearch.SingleWordExit
