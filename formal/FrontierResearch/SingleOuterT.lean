import FrontierResearch.SingleOuterB

/-! U t b x = t P₁ … Pₘ (b Q₁ … Qₙ x) R₁ … Rᵣ.
Inspect the primary arguments separately in this order. -/
namespace FrontierResearch.SingleOuterT
open T SingleWire SingleLength SingleGrade SingleTerms
open SingleTail (Form pair shift old_call)
open SingleSeries (pad old_pad)
open SingleShape (Block dot)
open SingleRetract (eval degrees)
open SingleDouble (Tag Mark Read)
open SinglePeriod (sum multiple)

variable {f : Form} {p : Block} {ps ts : List Block}

theorem front (s : f.swap = false) (h : High f) : Per f (f.ps.length+1) := by
  have e : Per f (f.ps.length+R f+(f.rest.length+f.rest.length)) := by
    apply lower h
    rintro i ⟨a,o,w⟩
    refine ⟨_,old_call (old_k _) (old_call o (old_u _)),fun x => ?_⟩
    have e := merge (SingleTail.all f a (U f) (k ⬝ x))
      (SingleTail.all f k (W f a (U f)) x)
    rw [show R f+R f = f.rest.length+f.rest.length+1+1 by unfold R; omega] at e
    obtain ⟨b,t⟩ := strip e
    obtain ⟨z,d⟩ := strip t
    have v := all f b (a ⬝ (k ⬝ x)) z
    unfold pair at v
    rw [if_neg (by simp [s])] at v
    have p := shift (w (k ⬝ x)) (merge (merge (extra (count _ _ _) _) v) d)
    let j := f.ps.length+R f+(f.rest.length+f.rest.length)
    rw [show f.ps.length+1+R f+(f.rest.length+f.rest.length) = 1+j by unfold j; omega] at p
    apply remove (1+j) i
    rw [show 1+j+i = i+j+1 by omega,pad_add (i+j)]
    exact p
  exact minus e (sum (base h) (sum (base h) (base h))) (by unfold R; omega)

theorem incoming (s : f.swap = false) (a z : T 1) :
    Added (inner f a z) f.rest.length (U f ⬝ pad f.ps.length k ⬝ a ⬝ z) := by
  have e := lead f a k z
  unfold pair at e
  rw [if_neg (by simp [s])] at e
  unfold R at e
  rw [Nat.add_comm] at e
  exact cancel 1 _ e

theorem inside (s : f.swap = false) (h : High f) : Per f (f.qs.length+1) := by
  have e : Per f (f.qs.length+1+(f.rest.length+f.rest.length)) := by
    apply lower h
    rintro i ⟨a,o,w⟩
    let b := U f ⬝ pad f.ps.length k
    refine ⟨W f a b,old_call o (old_ap (old_u _) (old_pad _ (old_k _))),fun x => ?_⟩
    have v := merge (incoming s _ _) (SingleTail.run f a b x)
    have p := shift (w x) (merge (extra (count _ _ _) _) v)
    rw [Nat.add_comm i] at p
    exact remove _ _ p
  exact minus e (sum (base h) (base h)) (by omega)

theorem select (e : f.ps = ps ++ p :: ts) : Read f p (ts.length+R f) := by
  refine ⟨_,SingleTail.pair_old (old_k _) (old_pad ps.length (old_k _)),fun z => ?_⟩
  have h := all f k (pad ps.length k) z
  rw [e,join,args] at h
  have v := shift (push (drop z k ps) _) (merge (extra (count _ _ _) _) h)
  rw [show ts.length+1+R f = 1+(ts.length+R f) by omega] at v
  exact cancel 1 _ v

theorem period (h : High f) (e : f.ps = ps ++ p :: ts) :
    Per f (degrees p+ts.length+2) := by
  obtain ⟨v,o,d⟩ := select e
  have a : Per f (degrees p+(ts.length+R f)+R f) :=
    expose h o (fun x => merge (SingleRear.spine x p) (d x))
  exact minus a (sum (base h) (base h)) (by unfold R; omega)

end FrontierResearch.SingleOuterT
