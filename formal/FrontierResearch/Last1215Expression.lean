import FrontierResearch.Last1215Map

/-! Preservation of the machine step and of the whole body. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)

variable {α β : Type} {o : α → α → α} {u : β → β → β} {r : α → β → Prop}
variable {k g a b d f q s t y x z : α} {K G A B D F Q S T Y X Z : β}

namespace Morph
variable (h : Morph o u r)
include h

theorem hd (v : r k K) (j : r s S) :
    r (hd o k s) (hd u K S) := h.ap (h.field v j) v

theorem tl (v : r k K) (j : r s S) :
    r (tl o k s) (tl u K S) := h.field v (h.field v j)

theorem guard (v : r k K) (j : r s S) (p : r y Y) :
    r (guard o k s y) (guard u K S Y) :=
  h.select (h.ap j v) p (h.ap v v)

theorem doK (v : r k K) (w : r g G) (j : r s S) :
    r (doK o k g s) (doK u K G S) :=
  h.guard v j (h.guard v (h.tl v j)
    (h.invoke v w (h.hd v j) (h.tl v (h.tl v j))))

theorem doS (v : r k K) (w : r g G) (j : r s S) :
    r (doS o k g s) (doS u K G S) := by
  have f := h.tl v j
  have b := h.tl v f
  have x := h.hd v b
  have a := h.push v w (h.node v w (h.hd v f) x) (h.tl v b)
  exact h.guard v j (h.guard v f (h.guard v b
    (h.invoke v w (h.hd v j) (h.push v w x a))))

theorem doAp (v : r k K) (w : r g G) (i : r d D) (j : r s S) :
    r (doAp o k g d s) (doAp u K G D S) :=
  h.invoke v w (h.ap i v) (h.push v w (h.field v i) j)

theorem doStop (v : r k K) (j : r s S) :
    r (doStop o k s) (doStop u K S) :=
  h.select (h.ap j v) (h.ap v v) v

theorem dispatch (v : r k K) (w : r g G) (i : r t T) (l : r d D) (j : r s S) :
    r (dispatch o k g t d s) (dispatch u K G T D S) :=
  h.choice i (h.doK v w j) (h.doS v w j) (h.doAp v w l j)
    (h.doStop v j) (h.ap v v)

theorem execute (v : r k K) (w : r g G) (i : r q Q) :
    r (execute o k g q) (execute u K G Q) :=
  h.dispatch v w (h.ap (h.ap i v) v) (h.field v (h.ap i v)) (h.field v i)

theorem switch (v : r k K) (w : r g G) (i : r z Z) :
    r (switch o k g z) (switch u K G Z) :=
  h.select (h.ap (h.field v i) v) v (h.ap v (h.execute v w (h.tl v (h.field v i))))

theorem block (i : r z Z) (m : CL) (l : Nat) :
    r (block o z m l) (block u Z m l) := by
  have v := h.ap i i
  have w := h.engine v i
  exact h.gate i (h.switch v w i) (h.test v w m) l

theorem expand (v : r a A) (w : r b B) (i : r z Z) (m : CL) (l : Nat) :
    r (expand o a b z m l) (expand u A B Z m l) :=
  h.shell v w i (h.block i m l)

end Morph

end FrontierResearch.Last1215
