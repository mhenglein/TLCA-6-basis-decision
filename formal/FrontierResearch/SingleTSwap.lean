import FrontierResearch.SingleBSwap

/-! Exchange in the outer-t order. The first-operand construction
works even with a single leading block. -/
namespace FrontierResearch.SingleTSwap
open T SingleWire SingleLength SingleGrade SingleCompose3 SingleTFill
open SingleLink (Link Fit)
open SingleTail (Form shift old_call)
open SingleSeries (pad old_pad)
open SingleRetract (eval degrees)
open SingleShape (Block)
open SinglePeriod (sum multiple)

variable {f : Form} {p q : Block} {ps qs : List Block}
variable {v : T 1 → T 1} {i : Bool} {b : T 1}

theorem inner_degree (s : f.swap = false) (h : High f) (l : f.qs = q :: qs) :
    Per f (degrees q + qs.length+1) := by
  let a := U f ⬝ pad f.ps.length k ⬝ k
  have e : Increases a (degrees q+qs.length+f.rest.length) := by
    intro x
    have u := SingleOuterT.incoming s k x
    unfold SingleTerms.inner at u
    rw [l,SingleTerms.args] at u
    have t := merge (extra (SingleTerms.count _ _ _) _) u
    rw [show qs.length+1+f.rest.length = 1+(qs.length+f.rest.length) by omega] at t
    rw [Nat.add_assoc]
    exact merge (SingleRear.spine x q) (cancel 1 _ t)
  have o : Known f a := old_ap (old_ap (old_u _) (old_pad _ (old_k _))) (old_k _)
  exact minus (expose h o e) (sum (base h) (base h)) (by unfold R; omega)

theorem links (fit : Fit f) (r : Link f i v) (n : Nat) :
    Link f (if n%2 = 0 then i else !i) (fun x => chain f (v x) n) := by
  induction n with
  | zero => exact r
  | succ n ih =>
    rw [show (if (n+1)%2 = 0 then i else !i) = !(if n%2 = 0 then i else !i) by
      split <;> split <;> simp <;> omega]
    exact SingleLink.outer fit (old_k _) ih

def total (f : Form) (p : Block) := R f+cost f p+R f+R f*f.qs.length
def L (f : Form) (p q : Block) (b a : T 1) :=
  chain f (W f (U f ⬝ pad f.ps.length b) (send f p q a)) f.qs.length

theorem turn (s : f.swap = false) (e : f.ps = ps ++ [p]) (l : f.qs = q :: qs)
    (w : Wraps b (total f p)) (a x : T 1) :
    Conv (L f p q b a ⬝ x) (x ⬝ a) := by
  let g := U f ⬝ pad f.ps.length b
  let t := W f g (send f p q a)
  let y := pad f.qs.length x
  have v := shift (arg b (SingleTerms.take f x a)) (SingleTerms.lead f y b a)
  unfold SingleTail.pair at v
  rw [if_neg (by simp [s])] at v
  have u := merge (merge (merge v (action s e l a (g ⬝ y)))
    (SingleTail.all f g (send f p q a) y)) (pass f t x f.qs.length)
  exact SingleTail.finish (shift (w _) u)

theorem linked (fit : Fit f) (n : f.qs.length%2 = 1)
    (d : degrees p%2 = 0) (u : degrees q%2 = 1) (o : Known f b) :
    Link f false (L f p q b) := by
  have v := SingleLink.odd_pad (f := f) .hole u
  have t := SingleLink.even_pad v (n := f.qs.length+1) (by omega)
  have a : Link f false (initial f q) := Link.right
    (old_ap (old_u _) (old_pad _ (old_ap (old_u _) (old_pad _ (old_k _))))) t
  have z := links fit a (degrees p)
  rw [if_pos d] at z
  have j := links fit (SingleLink.outer fit (old_ap (old_u _) (old_pad f.ps.length o)) z)
    f.qs.length
  rw [if_neg (by omega : ¬ f.qs.length%2 = 0)] at j
  exact j

theorem total_odd (n : f.qs.length%2 = 1) (d : degrees p%2 = 0) (r : R f%2 = 1) :
    total f p % 2 = 1 := by
  have l : f.rest.length%2 = 0 := by unfold R at r; omega
  have a : (R f * degrees p)%2 = 0 := by rw [Nat.mul_mod,r,d]
  have z : (R f * f.qs.length)%2 = 1 := by rw [Nat.mul_mod,r,n]
  unfold total cost
  omega

theorem result (s : f.swap = false) (h : High f) (r : R f%2 = 1) (o : f.ps ≠ []) :
    (Fit f ∧ Nonempty (Turn f)) ∨ Complete (LastBlock.basis (SingleTail.row f)) := by
  have a : SingleCopy.allowed f := .inr o
  have t := SingleTMark.parity s h o
  rcases even a t (SingleOuterT.front s h) with m | done
  · rcases even a t (SingleOuterT.inside s h) with n | done
    · have j : f.qs.length%2 = 1 := by omega
      have fit : Fit f := by simp [Fit,s,j]; omega
      obtain ⟨ps,p,e⟩ := (List.eq_nil_or_concat f.ps).resolve_left o
      rw [List.concat_eq_append] at e
      rcases even a t (SingleOuterT.period (ts := []) h e) with d | done
      · have z : degrees p%2 = 0 := by simp at d; omega
        cases l : f.qs with
        | nil => rw [l] at j; contradiction
        | cons q qs =>
          rcases even a t (inner_degree s h l) with u | done
          · rw [l,List.length_cons] at j
            have y : degrees q%2 = 1 := by omega
            have nj : f.qs.length%2 = 1 := by rw [l,List.length_cons]; exact j
            obtain ⟨_,g,w⟩ := odd t _ (total_odd nj z r)
            exact .inl ⟨fit,⟨⟨_,linked fit nj z y g,turn s e l w⟩⟩⟩
          exact .inr done
      exact .inr done
    exact .inr done
  exact .inr done

end FrontierResearch.SingleTSwap
