import FrontierResearch.SingleTest

/-! The affine probe only needs head steps. An operand may wait until
the parent head is exposed. A search for the initial program is unbounded. -/
namespace FrontierResearch.SingleObserve
open T Head Parallel Cancel
open SingleTest (Test exact_test)
open LastBlock (basis)
open Consume (Tree)

theorem step {i : V n} {u v t : T n} (h : Step (var i ⬝ u ⬝ v) t) :
    ∃ a b, t = var i ⬝ a ⬝ b ∧ Step u a ∧ Step v b := by
  cases h with
  | ap l r =>
    obtain ⟨a,e,p⟩ := step_head_cancel l
    cases e
    exact ⟨_,_,rfl,p,r⟩

theorem steps {i : V n} {u v t : T n} (h : Steps (var i ⬝ u ⬝ v) t) :
    ∃ a b, t = var i ⬝ a ⬝ b ∧ Steps u a ∧ Steps v b := by
  generalize e : var i ⬝ u ⬝ v = w at h
  induction h generalizing u v with
  | refl => exact ⟨_,_,e.symm,.refl _,.refl _⟩
  | more m _ ih =>
    subst_vars
    obtain ⟨a,b,e,p,q⟩ := step m
    obtain ⟨t,w,r,s,l⟩ := ih e.symm
    exact ⟨_,_,r,.more p s,.more q l⟩

theorem cancel_two {i : V n} {u v p q : T n}
    (h : Conv (var i ⬝ u ⬝ v) (var i ⬝ p ⬝ q)) : Conv u p ∧ Conv v q := by
  obtain ⟨w,a,b⟩ := common h
  obtain ⟨x,y,rfl,v,t⟩ := steps a
  obtain ⟨m,l,e,u,r⟩ := steps b
  cases e
  exact ⟨(steps_conv v).trans (steps_conv u).symm,(steps_conv t).trans (steps_conv r).symm⟩

def Witness (c : TriadRows.Row) :=
  ∃ p : T 2, Tree (basis c) p ∧ ∃ l r q,
    Path (wk (wk p) ⬝ SingleTest.y ⬝ SingleTest.x) (SingleTest.a ⬝ l ⬝ r) ∧
    Path l SingleTest.x ∧ Path r (SingleTest.b ⬝ q) ∧ Path q SingleTest.y

theorem trace_iff : Test c ↔ Witness c := by
  constructor
  · rintro ⟨p,h,e⟩
    obtain ⟨v,t,r⟩ := expose e (.push (.push .base))
    cases r with
    | push u =>
      cases u with
      | push g =>
        cases g
        obtain ⟨a,b⟩ := cancel_two ((steps_conv t.steps).symm.trans e)
        obtain ⟨w,d,z⟩ := expose b (.push .base)
        cases z with
        | push v =>
          cases v
          exact ⟨_,h,_,_,_,t,expose_name a,d,
            expose_name (conv_head_cancel ((steps_conv d.steps).symm.trans b))⟩
  · rintro ⟨p,h,l,r,q,t,a,b,d⟩
    exact ⟨p,h,(steps_conv t.steps).trans (.ap (.ap (.refl _) (steps_conv a.steps))
      ((steps_conv b.steps).trans (.ap (.refl _) (steps_conv d.steps))))⟩

theorem uniform (rep : SinglePayload.repeated c) :
    Complete (basis c) ↔ Witness c := (exact_test rep).trans trace_iff

end FrontierResearch.SingleObserve
