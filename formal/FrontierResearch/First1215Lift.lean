import FrontierResearch.First1215Syntax

/-! Expansion respects every relation preserved by application. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

structure Compatible {α β : Type} (o : α → α → α) (u : β → β → β) (r : α → β → Prop) : Prop where
  ap : ∀ {a b c d}, r a b → r c d → r (o a c) (u b d)

variable {α β : Type} {o : α → α → α} {u : β → β → β} {r : α → β → Prop}
variable {k g a b d f t y x : α} {K G A B D F T Y X : β}

theorem Compatible.pad (h : Compatible o u r) (v : r k K) (i : Nat) (w : r a A) :
    r (pad o k i a) (pad u K i A) := by
  induction i with
  | zero => exact w
  | succ _ ih => exact h.ap v ih

theorem Compatible.tag (h : Compatible o u r) (v : r k K) (i : Nat) :
    r (tag o k i) (tag u K i) := by
  induction i with
  | zero => exact v
  | succ _ ih => exact h.ap v ih

theorem Compatible.choice (h : Compatible o u r)
    (s : r t T) (v : r a A) (w : r b B) (j : r d D) (l : r f F) (p : r x X) :
    r (choice o t a b d f x) (choice u T A B D F X) := by
  unfold RankMachine.choice
  repeat first | assumption | apply h.ap

theorem Compatible.make (h : Compatible o u r)
    (v : r k K) (w : r g G) (l : r t T) (j : r a A) :
    r (make o k g t a) (make u K G T A) :=
  h.ap (h.ap w l) (h.pad v 2 (h.ap w (h.pad v 2 j)))

theorem Compatible.single (h : Compatible o u r) (v : r k K) (w : r g G) (j : r b B) :
    r (single o k g b) (single u K G B) := h.make v w v j

theorem Compatible.pair (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : r a A) (j : r b B) :
    r (pair o k g a b) (pair u K G A B) := h.make v w (h.single v w j) i

theorem Compatible.first (h : Compatible o u r) (v : r k K) (i : r a A) :
    r (first o k a) (first u K A) := h.ap i (h.tag v _)

theorem Compatible.second (h : Compatible o u r) (v : r k K) (i : r a A) :
    r (second o k a) (second u K A) := h.ap (h.ap i (h.tag v _)) v

theorem Compatible.star (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : r a A) (j : r b B) :
    r (star o k g a b) (star u K G A B) :=
  h.ap (h.ap (h.ap w (h.pair v w w (h.pair v w i j))) (h.tag v 3)) v

theorem Compatible.state (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : Nat) (j : r d D) :
    r (state o k g i d) (state u K G i D) := h.pair v w (h.tag v i) j

theorem Compatible.cases5 (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : r t T) (j : r d D) (l : r b B) :
    r (cases5 o k g t d b) (cases5 u K G T D B) :=
  h.choice i (h.state v w _ l) j (h.state v w _ l)
    (h.state v w _ (h.pair v w j l))
    (h.star v w (h.star v w (h.first v j) l) (h.star v w (h.second v j) l))

theorem Compatible.dispatch (h : Compatible o u r)
    (v : r k K) (w : r g G) (i : r a A) (j : r b B) :
    r (dispatch o k g a b) (dispatch u K G A B) :=
  h.cases5 v w (h.first v i) (h.second v i) j

theorem Compatible.execute (h : Compatible o u r) (v : r k K) (i : r a A) :
    r (execute o k a) (execute u K A) :=
  h.dispatch v (h.first v i) (h.first v (h.second v i)) (h.second v (h.second v i))

theorem Compatible.code (h : Compatible o u r) (v : r k K) (w : r g G) (m : CL) :
    r (code o k g m) (code u K G m) := by
  induction m with
  | k => exact h.state v w 0 v
  | s => exact h.state v w 2 v
  | ap _ _ p q => exact h.star v w p q

theorem Compatible.test (h : Compatible o u r) (v : r k K) (w : r g G) (m : CL) :
    r (test o k g m) (test u K G m) :=
  h.star v w (h.code v w (.ap m .k)) v

end FrontierResearch.First1215
