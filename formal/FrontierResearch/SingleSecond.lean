import FrontierResearch.SingleRoute

/-! Exchange when b heads the body. Peel two partial U calls. The first
trailing block receives the static argument wrapped to its head arity. -/
namespace FrontierResearch.SingleSecond
open T SingleWire SingleLength SingleTail SingleRoute
open SingleSeries (pad old_pad)
open SingleRetract (degrees eval)

def keep (d : Form) := (d.rest.length+1) + d.rest.length + ((d.rest.length+1) + d.rest.length)

def slot (d : Form) (p a : T n) :=
  into d p (u (row d) ⬝ pad d.qs.length a) d.ps.length

theorem slot_old {p a : T (n+1)} (hp : Old (row d) p) (ha : Old (row d) a) :
    Old (row d) (slot d p a) :=
  old_into hp (old_ap (old_u _) (old_pad _ ha)) _

theorem slot_act {p : T n} (s : d.swap = true) (wp : Wraps p (amount d)) (a x : T n) :
    Conv (slot d p a ⬝ x) (call d a x) := by
  unfold call pair
  rw [s]
  exact feed_into wp _ _ _

def front (d : Form) (p : T n) := into d p (u (row d)) d.qs.length

def l (d : Form) (p e a : T n) :=
  call d (front d p) (h d p (slot d p (pad (degrees d.first+1) a))
    (slot d p (k ⬝ pad d.ps.length e)))

theorem old_l {p e a : T (n+1)} (hp : Old (row d) p) (he : Old (row d) e)
    (ha : Old (row d) a) : Old (row d) (l d p e a) :=
  old_call (old_into hp (old_u _) _)
    (old_h hp (slot_old hp (old_pad _ ha)) (slot_old hp (old_ap (old_k _) (old_pad _ he))))

theorem begin_l {p : T n} (s : d.swap = true) (wp : Wraps p (amount d)) (e a x : T n) :
    Added (call d (pad (degrees d.first+1) a) (call d (k ⬝ pad d.ps.length e)
      (u (row d) ⬝ pad d.qs.length x))) (d.rest.length+1) (l d p e a ⬝ x) := by
  let A := pad (degrees d.first+1) a
  let B := k ⬝ pad d.ps.length e
  have first := all d (front d p) (h d p (slot d p A) (slot d p B)) x
  have m := shift (after wp _ _ _) first
  have f := feed_into wp (u (row d)) x d.qs.length
  have g := (Conv.ap (.refl (slot d p B)) f).trans (slot_act s wp B _)
  exact shift ((Conv.ap (.refl _) g).trans (slot_act s wp A _)) m

theorem action {p e : T n} (s : d.swap = true) (wp : Wraps p (amount d))
    (we : Wraps e (keep d)) (a x : T n) : Conv (l d p e a ⬝ x) (x ⬝ a) := by
  let y := pad (degrees d.first) a
  let t := u (row d) ⬝ pad d.qs.length x
  let B := k ⬝ pad d.ps.length e
  obtain ⟨w,v⟩ := strip (begin_l s wp e a x)
  have m := merge (all d (k ⬝ y) (call d B t) w) v
  have g := shift (Conv.ap (.refl (call d B t)) (k_two y w)) m
  have z := merge (run d B t y) g
  have j : Conv (t ⬝ (B ⬝ y) ⬝ eval y d.first) (call d x e ⬝ a) := by
    unfold call pair
    rw [s]
    exact .ap (.ap (.refl t) (k_two _ _)) (unpad _ _)
  have r := merge (all d x e a) (shift j z)
  rw [show d.rest.length+1+(d.rest.length+(d.rest.length+1+d.rest.length)) = keep d by
    unfold keep; omega] at r
  exact finish (shift (we _) r)

theorem flip {p e : T (n+1)} (s : d.swap = true) (hp : Old (row d) p) (he : Old (row d) e)
    (wp : Wraps p (amount d)) (we : Wraps e (keep d)) : Flip d n :=
  ⟨l d p e,old_l hp he,action s wp we⟩

end FrontierResearch.SingleSecond
