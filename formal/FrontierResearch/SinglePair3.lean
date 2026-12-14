import FrontierResearch.SingleBindOdd

/-! Factor the desired pair as a threefold composition so both
one-hole expressions can be abstracted at odd depth. -/
namespace FrontierResearch.SinglePair3
open T SingleWire SingleGrade SingleLink SingleCompose3
open SingleSeries (pad old_pad)
open SingleTail (Form old_call)
open SingleBindOdd (Real)
variable {f : Form}

def C (t : Three f) (v : Turn f) := W f (v.L k) t.e
def B (t : Three f) (v : Turn f) (a : T 1) := W f (v.L a) (C t v)

theorem oldC (t : Three f) (v : Turn f) : Known f (C t v) :=
  old_call (oldL v (old_k _)) t.known

theorem split (t : Three f) (v : Turn f) (e : Fit f) :
    ∃ J u V, Link f true J ∧ Known f u ∧ Link f true V ∧
      ∀ z a, Conv (J z ⬝ (u ⬝ V a)) (W f (v.L z) (B t v a)) := by
  have h : Link f false (B t v) := SingleLink.inner e v.link (oldC t v)
  obtain ⟨m,n⟩ := e
  cases s : f.swap with
  | true =>
    simp only [s,if_true] at m n
    let J := fun z => U f ⬝ pad f.qs.length (v.L z)
    have g : Link f true J := .right (old_u _) (even_pad v.link n)
    by_cases b : f.ps.length = 0
    · refine ⟨J,_,J,g,oldL v (oldC t v),g,fun z a => ?_⟩
      unfold B W SingleTail.call SingleTail.pair
      simp only [if_pos s,b]
      exact arg (J z) (v.turn _ _)
    · refine ⟨J,k,_,g,old_k _,odd_pad h (n := f.ps.length-1) (by omega),fun z a => ?_⟩
      unfold W SingleTail.call SingleTail.pair
      rw [if_pos s,← SingleSeries.pad_succ,show f.ps.length-1+1 = f.ps.length by omega]
      exact .refl _
  | false =>
    simp only [s,Bool.false_eq_true,if_false] at m n
    have g := SingleLink.nest v.link (odd_pad v.link n)
    refine ⟨_,U f,_,g,old_u _,odd_pad h m,fun z a => ?_⟩
    unfold W SingleTail.call SingleTail.pair
    rw [if_neg (by simp [s])]
    exact v.turn _ _

structure PairKit (f : Form) where
  t : Three f
  v : Turn f
  fit : Fit f
  e : T 1
  old : Known f e
  wraps : SingleLength.Wraps e 3
  P : T 1
  known : Known f P
  pair : ∀ z a b, Conv (P ⬝ z ⬝ a ⬝ b) (b ⬝ z ⬝ a ⬝ k)

theorem kit (t : Three f) (v : Turn f) (e : Fit f) (o : Odds f) : Nonempty (PairKit f) := by
  obtain ⟨J,u,V,j,r,w,c⟩ := split t v e
  obtain ⟨a,oa,h⟩ := SingleBindOdd.abstract_one t v w
  obtain ⟨b,ob,g⟩ := SingleBindOdd.abstract_one t v (first t e j r oa)
  obtain ⟨l,p,d⟩ := o 3 rfl
  refine ⟨⟨t,v,e,_,p,d,b,ob,fun z x y => ?_⟩⟩
  have q : Conv (b ⬝ z ⬝ x) (G t (v.L k) (v.L x) (v.L z)) :=
    (push (g z) x).trans ((act t (J z) u a x).trans
      ((arg (J z) (arg u (h x))).trans (c z x)))
  exact (push q y).trans ((act t _ _ _ y).trans
    ((v.turn _ _).trans (push ((v.turn _ _).trans (push (v.turn _ _) _)) _)))

end FrontierResearch.SinglePair3
