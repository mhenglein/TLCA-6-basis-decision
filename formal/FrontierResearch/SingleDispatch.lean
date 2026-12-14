import FrontierResearch.SingleLayout

/-! The selector retains a chosen operand and consumes its successor. Every call below preserves the exact operand count. Last is needed only for calls returning to U f. -/
namespace FrontierResearch.SingleDispatch
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck SingleLayout
open SingleBackSlots (coeff)
open SingleMiddle (Useful)

def skipN (s : Spec) := n s + loc s - 1
def eraseN (s : Spec) (t : Nat) := t + M s - (n s + loc s) - 1
def firstArg (s : Spec) (y : Nat) := coeff s (y+H s-1)
def selector (s : Spec) (y : Nat) := pad (skipN s) (op s ⬝ firstArg s y)

theorem trim (s : Spec) : skipN s + 1 = n s + loc s := by
  have := lo s
  unfold skipN
  omega

theorem length (s : Spec) {t : Nat} (a : skipN s + 3 ≤ t) :
    eraseN s t + n s + loc s + 1 = t + M s := by
  have := trim s
  unfold eraseN
  omega

theorem known (s : Spec) (y : Nat) : ok s (selector s y) :=
  SingleSeries.old_pad _ (old_ap (old_u _) (SingleBackSlots.old _ _))

theorem fire (s : Spec) (y : Nat) {l : Terms} {p : T 1} (v : Hit l (skipN s) p)
    (q : skipN s + 3 ≤ l.length) :
    ∃ r : Terms, r.length = eraseN s l.length + 1 ∧ Hit r 0 (firstArg s y) ∧
      (∀ f, Last l f → Last r f) ∧ Conv (app (selector s y) l) (app p r) := by
  have g := discard (d := skipN s) (op s ⬝ firstArg s y) l (by omega)
  obtain ⟨u,e⟩ := v
  have h := congrArg List.length e
  rw [List.length_drop,List.length_cons] at h
  obtain ⟨w,t,rfl⟩ := nonempty (l := u) (by omega)
  rw [List.length_cons] at h
  rw [e] at g
  refine ⟨add s (firstArg s y) w ++ t,?_,?_,?_,g.trans (reduce _ _ _ _ _)⟩
  · have := length s q
    have := trim s
    rw [List.length_append,sum]
    omega
  · rw [start,List.cons_append]
    exact head _ _
  · intro f a
    have r := after (n := skipN s) a (by omega)
    rw [e] at r
    exact keep _ (lastOne (lastOne r (by rw [List.length_cons]; omega)) (by omega))

theorem select (s : Spec) (y : Nat) {l : Terms} {p f : T 1} (v : Hit l (skipN s) p)
    (q : skipN s + 3 ≤ l.length) (a : Last l f) (r : Conv p (coeff s (eraseN s l.length))) :
    Conv (app (selector s y) l) (op s ⬝ f) := by
  obtain ⟨t,e,_,b,g⟩ := fire s y v q
  exact g.trans ((lift r _).trans (leave (b _ a) e.symm))

theorem special (s : Spec) (y : Nat) {l : Terms} {p f : T 1} (v : Hit l (skipN s) p)
    (q : skipN s + 3 ≤ l.length) (a : Last l f) (r : Useful s y p)
    (e : y = eraseN s l.length) :
    Conv (app (selector s y) l) (op s ⬝ f) := by
  rcases r with u | ⟨z,o,d⟩
  · rw [e] at u
    exact select s y v q a u
  obtain ⟨t,b,⟨w,j⟩,c,g⟩ := fire s y v q
  rw [List.drop_zero] at j
  have k := c f a
  subst t
  rw [List.length_cons] at b
  have big := three s
  have := length s q
  have := trim s
  have i : 0 < w.length := by omega
  refine g.trans ((take (o _) w).trans ?_)
  exact leave (p := op s) (n := y+H s-1) (keep z (lastOne k i)) (by rw [List.length_append,d];omega)

end FrontierResearch.SingleDispatch
