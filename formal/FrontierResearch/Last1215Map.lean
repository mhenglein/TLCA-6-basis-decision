import FrontierResearch.Last1215Program

/-! All abbreviated expressions expand to application trees. This
lemma family covers substitution, reduction and changing the algebra
to count the leaves or produce the input bits. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)

variable {α β : Type} {o : α → α → α} {u : β → β → β} {r : α → β → Prop}
variable {k g a b d f q s t y x z : α} {K G A B D F Q S T Y X Z : β}

structure Morph {α β : Type} (o : α → α → α) (u : β → β → β) (r : α → β → Prop) : Prop where
  ap : ∀ {a b c d}, r a b → r c d → r (o a c) (u b d)

namespace Morph
variable (h : Morph o u r)
include h

theorem pad (v : r k K) (i : Nat) (w : r a A) :
    r (pad o k i a) (pad u K i A) := by
  induction i with
  | zero => exact w
  | succ _ ih => exact h.ap v ih

theorem trail (v : r k K) (i : Nat) (w : r a A) :
    r (trail o k i a) (trail u K i A) := by
  induction i with
  | zero => exact w
  | succ _ ih => exact h.ap ih v

theorem tag (v : r k K) (i : Nat) :
    r (tag o k i) (tag u K i) :=
  (SingleArbitrary1215.Compatible.mk h.ap).tag v i

theorem select (s : r t T) (v : r a A) (w : r b B) :
    r (select o t a b) (select u T A B) :=
  h.ap (h.ap (h.ap s (h.ap s v)) w) s

theorem choice (p : r t T) (v : r a A) (w : r b B) (j : r d D) (l : r f F) (m : r x X) :
    r (choice o t a b d f x) (choice u T A B D F X) :=
  (SingleArbitrary1215.Compatible.mk h.ap).choice p v w j l m

theorem field (v : r k K) (t : r a A) :
    r (field o k a) (field u K A) := h.ap t (h.tag v 2)

theorem engine (v : r k K) (t : r z Z) :
    r (engine o k z) (engine u K Z) := h.ap (h.field v (h.field v t)) v

theorem check (w : r g G) (v : r a A) (m : r t T) (e : r k K) :
    r (check o g a t k) (check u G A T K) := h.ap (h.ap (h.ap w v) m) e

theorem layer (v : r k K) (w : r g G) (t : r y Y) :
    r (layer o k g y) (layer u K G Y) := by
  have b := h.pad v 6 t
  have a := h.check w b (h.tag v 3) v
  exact h.ap a (h.ap a (h.check w b v v))

theorem layers (v : r k K) (w : r g G) (t : r z Z) (i : Nat) :
    r (layers o k g z i) (layers u K G Z i) := by
  induction i with
  | zero => exact t
  | succ _ ih => exact h.layer v w ih

theorem gate (t : r z Z) (j : r a A) (p : r b B) (i : Nat) :
    r (gate o z a b i) (gate u Z A B i) := by
  have v := h.ap t t
  exact h.trail v _ (h.ap j (h.pad p 5 (h.pad v i (h.layers v (h.engine v t) t 5))))

theorem shell (v : r a A) (w : r b B) (f : r z Z) (g : r t T) :
    r (shell o a b z t) (shell u A B Z T) := h.ap (h.ap (h.ap w (h.ap v f)) g) (h.ap f f)

theorem readout (v : r k K) (w : r g G) (i : r a A) (j : r b B) :
    r (readout o k g a b) (readout u K G A B) :=
  h.ap (h.ap w (h.ap w (h.ap v i))) (h.ap w (h.ap v j))

theorem pair (v : r k K) (w : r g G) (i : r a A) (j : r b B) :
    r (pair o k g a b) (pair u K G A B) :=
  h.readout v w (h.pad v 4 i) (h.pad v 3 j)

theorem data (v : r k K) (w : r g G) (i : r d D) (j : r q Q) :
    r (data o k g d q) (data u K G D Q) :=
  h.pair v w i (h.pair v w w j)

theorem table (v : r k K) (w : r g G) (i : r d D) (j : r q Q) :
    r (table o k g d q) (table u K G D Q) :=
  h.readout v w (h.tag v 19) (h.pad v 7 (h.data v w i j))

theorem marker (v : r k K) (w : r g G) (i : r d D) (j : r q Q) (l : r y Y) :
    r (marker o k g d q y) (marker u K G D Q Y) :=
  h.ap (h.ap w (h.table v w i j)) (h.ap w l)

theorem runner (v : r k K) (w : r g G) :
    r (runner o k g) (runner u K G) := h.ap (h.ap w v) (h.ap v v)

theorem call (v : r k K) (w : r g G) (i : r q Q) :
    r (call o k g q) (call u K G Q) :=
  h.ap (h.runner v w) (h.marker v w (h.ap v v) i v)

theorem invoke (v : r k K) (w : r g G) (i : r t T) (j : r s S) :
    r (invoke o k g t s) (invoke u K G T S) :=
  h.call v w (h.pair v w i j)

theorem atom (v : r k K) (w : r g G) (i : Nat) :
    r (atom o k g i) (atom u K G i) := h.pair v w (h.tag v i) v

theorem node (v : r k K) (w : r g G) (i : r a A) (j : r b B) :
    r (node o k g a b) (node u K G A B) :=
  h.pair v w (h.tag v 2) (h.pair v w i j)

theorem encode (v : r k K) (w : r g G) (m : CL) :
    r (encode o k g m) (encode u K G m) := by
  induction m with
  | k => exact h.atom v w 0
  | s => exact h.atom v w 1
  | ap _ _ i j => exact h.node v w i j

theorem empty (v : r k K) (w : r g G) :
    r (empty o k g) (empty u K G) := h.pair v w (h.ap v v) v

theorem push (v : r k K) (w : r g G) (i : r x X) (j : r s S) :
    r (push o k g x s) (push u K G X S) :=
  h.pair v w v (h.pair v w i j)

theorem initial (v : r k K) (w : r g G) :
    r (initial o k g) (initial u K G) :=
  h.push v w (h.atom v w 4) (h.push v w (h.atom v w 3) (h.empty v w))

theorem test (v : r k K) (w : r g G) (m : CL) :
    r (test o k g m) (test u K G m) := h.invoke v w (h.encode v w m) (h.initial v w)

end Morph

end FrontierResearch.Last1215
