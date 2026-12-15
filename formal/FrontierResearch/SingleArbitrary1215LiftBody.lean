import FrontierResearch.SingleArbitrary1215Lift

/-! Homomorphic images of the two decoders, guards and whole body. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

variable {α β : Type} {o : α → α → α} {u : β → β → β} {r : α → β → Prop}
variable {k g a b d f t y x : α} {K G A B D F T Y X : β}

theorem Compatible.select (h : Compatible o u r)
    (v : r t T) (i : r a A) (j : r b B) :
    r (select o t a b) (select u T A B) :=
  h.ap (h.ap (h.ap v (h.ap v i)) j) v

theorem Compatible.key (h : Compatible o u r) (w : r t T) :
    r (key o t) (key u T) := h.ap (h.ap w w) w

theorem Compatible.get (h : Compatible o u r) (v : r k K) (w : r t T) :
    r (get o k t) (get u K T) :=
  h.ap (h.ap (h.ap (h.ap (h.ap
    (h.ap (h.ap (h.ap (h.ap w (h.tag v 7)) v) v) v) (h.tag v 3)) v) v) v) v

theorem Compatible.dummy (h : Compatible o u r) (v : r k K) (w : r t T) :
    r (dummy o k t) (dummy u K T) :=
  h.select (h.ap (h.ap (h.ap (h.ap (h.ap w (h.tag v 4)) v) v) v) v)
    (h.tag v 18) (h.tag v 8)

theorem Compatible.use (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : r y Y) (j : r d D) :
    r (use o k g y d) (use u K G Y D) := h.ap (h.ap (h.ap w i) (h.tag v 3)) j

theorem Compatible.pick (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : r a A) (j : r b B) :
    r (pick o k g a b) (pick u K G A B) := h.select (h.use v w v v) i j

theorem Compatible.program (h : Compatible o u r)
    (v : r k K) (w : r g G) (m : CL) :
    r (program o k g m) (program u K G m) := h.pick v w (h.test v w m) v

theorem Compatible.inner (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : r d D) (j : r a A) (l : r x X) :
    r (inner o k g d a x) (inner u K G D A X) :=
  h.ap (h.ap j (h.use v w (h.ap (h.ap v l) v) i)) w

theorem Compatible.repeatUse (h : Compatible o u r)
    (v : r k K) (w : r g G) (m : Nat) (j : r a A) :
    r (repeatUse o k g m a) (repeatUse u K G m A) := by
  induction m with
  | zero => exact j
  | succ _ ih => exact h.use v w ih v

theorem Compatible.middle (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : r t T) (j : r a A) :
    r (middle o k g t a) (middle u K G T A) :=
  h.repeatUse v w 15 (h.pad v 13 (h.ap
    (h.pick v w (h.first v (h.second v i)) v)
    (h.ap (h.pick v w (h.second v (h.second v i)) v) j)))

theorem Compatible.front (h : Compatible o u r)
    (m : CL) (i : r t T) (j : r x X) :
    r (front o m t x) (front u m T X) :=
  let v := h.key i
  let w := h.get v i
  h.middle v w i (h.inner v w (h.dummy v i) (h.program v w m) j)

theorem Compatible.field (h : Compatible o u r) (v : r t T) :
    r (field o t) (field u T) := h.ap v (h.tag (h.key v) 2)

theorem Compatible.instruction (h : Compatible o u r) (v : r t T) :
    r (instruction o t) (instruction u T) :=
  h.ap (h.key v) (h.execute (h.key v) (h.field v))

theorem Compatible.expand (h : Compatible o u r)
    (m : CL) (i : r a A) (j : r t T) (l : r x X) :
    r (expand o m a t x) (expand u m A T X) :=
  h.ap (h.ap (h.ap (h.ap (h.ap j (h.front m j l)) j) (h.instruction j)) i) (h.field j)

end FrontierResearch.SingleArbitrary1215
