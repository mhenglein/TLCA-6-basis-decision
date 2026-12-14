import FrontierResearch.SingleCompose3

/-! In the outer-b order two additional periods control the inner
padding count and the first trailing head arity. -/
namespace FrontierResearch.SingleBSwap
open T SingleWire SingleLength SingleGrade SingleCompose3
open SingleLink (Link Fit)
open SingleTail (Form shift old_call)
open SingleSeries (pad old_pad)
open SingleRetract (eval degrees)
open SinglePeriod (sum multiple)

variable {f : Form} {a : T 1}
def S (t : Three f) (a : T 1) :=
  prefixK t (U f ⬝ pad f.qs.length a) (f.ps.length/2)

theorem oldS (t : Three f) (h : Known f a) : Known f (S t a) :=
  old_prefix t (old_ap (old_u _) (old_pad _ h)) _

theorem applyS (t : Three f) (s : f.swap = true) (m : f.ps.length%2 = 0) (a x : T 1) :
    Conv (S t a ⬝ x) (W f a x) := by
  have v := prefix_act t (U f ⬝ pad f.qs.length a) x (f.ps.length/2)
  rw [show 2*(f.ps.length/2) = f.ps.length by omega] at v
  unfold W SingleTail.call SingleTail.pair
  rw [if_pos s]
  exact v

theorem inside (t : Three f) (s : f.swap = true) (m : f.ps.length%2 = 0)
    (h : High f) : Per f (f.qs.length+2) := by
  let a := pad f.ps.length (k : T 1)
  have v : Increases (W f (U f) (S t (k ⬝ a))) (f.qs.length+1+3*f.rest.length) := by
    intro x
    let z := eval x f.first
    have u := shift (push (applyS t s m (k ⬝ a) (U f ⬝ x)) z)
      (SingleTail.run f (U f) (S t (k ⬝ a)) x)
    have b := shift (push (arg (U f ⬝ x) (k_two a z)) (eval z f.first))
      (SingleTail.run f (k ⬝ a) (U f ⬝ x) z)
    let w := eval z f.first
    have d := SingleTerms.lead f x k w
    unfold SingleTail.pair at d
    rw [if_pos s] at d
    unfold R at d
    rw [Nat.add_comm] at d
    have q := cancel 1 f.rest.length d
    rw [show f.qs.length+1+3*f.rest.length =
      f.qs.length+1+f.rest.length+f.rest.length+f.rest.length by omega]
    exact merge (merge (merge (extra (SingleTerms.count _ _ _) _) q) b) u
  have o := old_call (old_u _) (oldS t (old_ap (old_k _) (old_pad f.ps.length (old_k _))))
  exact minus (expose h o v) (multiple (base h) (e := f.rest.length*4) ⟨_,rfl⟩)
    (j := f.qs.length+2) (by unfold R; omega)

theorem spine (s : f.swap = true) (h : High f) : Per f (degrees f.first) := by
  have u := old_ap (old_ap (old_u (SingleTail.row f)) (old_k _))
    (old_pad (f.ps.length+1) (old_k (n := 0) _))
  let b := U f ⬝ k ⬝ pad (f.ps.length+1) k
  have e : Per f (degrees f.first+(f.rest.length+f.rest.length)) := by
    apply lower h
    rintro i ⟨a,o,w⟩
    refine ⟨_,old_call o u,fun x => ?_⟩
    let z := a ⬝ x
    have d := SingleTerms.act f k (pad f.ps.length (k ⬝ k)) z
    have q := (push (SingleTerms.drop z (k ⬝ k) f.ps) (SingleTerms.inner f k z)).trans
      (k_two _ _)
    have j := shift (push q _) d
    unfold SingleTail.pair at j
    rw [if_pos s] at j
    have r := SingleTail.all f a b x
    unfold b at r
    rw [pad_add] at r
    have t := merge j r
    rw [show f.rest.length+R f = 1+(f.rest.length+f.rest.length) by unfold R; omega] at t
    have l := merge (SingleRear.spine z f.first) (cancel 1 _ t)
    have a := shift (w x) l
    rw [Nat.add_comm i,← pad_add f.ps.length] at a
    exact remove _ _ a
  exact minus e (sum (base h) (base h)) (by omega)

def box (t : Three f) (a c : T 1) := W f (S t (k ⬝ a)) (S t (k ⬝ c))

theorem unbox (t : Three f) (s : f.swap = true) (m : f.ps.length%2 = 0)
    (a c x : T 1) :
    Added (x ⬝ a ⬝ eval c f.first) (f.rest.length+R f+f.rest.length)
      (box t a c ⬝ x) := by
  let b := S t (k ⬝ a)
  let z := eval x f.first
  have h := shift (push (applyS t s m (k ⬝ c) (b ⬝ x)) z)
    (SingleTail.run f b (S t (k ⬝ c)) x)
  have v := shift (push (applyS t s m (k ⬝ a) x) c)
    (shift (arg (b ⬝ x) (k_two c z)) (SingleTail.all f (k ⬝ c) (b ⬝ x) z))
  have d := shift (push (arg x (k_two a c)) _) (SingleTail.run f (k ⬝ a) x c)
  exact merge (merge d v) h

def inject (t : Three f) := prefixK t (U f) (f.qs.length/2)
def L (t : Three f) (b a : T 1) :=
  W f (inject t) (box t (pad f.ps.length b) (pad (degrees f.first) a))

theorem turn (t : Three f) (s : f.swap = true)
    (m : f.ps.length%2 = 0) (n : f.qs.length%2 = 0)
    {b : T 1} (w : Wraps b (5*f.rest.length+3)) (a x : T 1) :
    Conv (L t b a ⬝ x) (x ⬝ a) := by
  let c := pad (degrees f.first) a
  have d := prefix_act t (U f) x (f.qs.length/2)
  rw [show 2*(f.qs.length/2) = f.qs.length by omega] at d
  have h : Conv (inject t ⬝ x ⬝ pad f.ps.length b ⬝ eval c f.first) (W f x b ⬝ a) := by
    unfold W SingleTail.call SingleTail.pair
    rw [if_pos s]
    exact .ap (push d _) (SingleTail.unpad f.first a)
  have r := shift h (unbox t s m (pad f.ps.length b) c (inject t ⬝ x))
  have v := merge (merge (SingleTail.all f x b a) r)
    (SingleTail.all f (inject t) (box t (pad f.ps.length b) c) x)
  rw [show R f+(f.rest.length+R f+f.rest.length)+R f = 5*f.rest.length+3 by unfold R; omega] at v
  exact SingleTail.finish (shift (w _) v)

theorem linked (t : Three f) (fit : Fit f)
    (n : f.qs.length%2 = 0) (d : degrees f.first%2 = 0)
    {b : T 1} (o : Known f b) : Link f false (L t b) := by
  have p := SingleLink.even_pad (f := f) .hole d
  have v := SingleLink.even_pad (Link.right (old_k _) p) n
  have l := link_prefix t fit (Link.right (old_u _) v) (f.ps.length/2)
  have g := oldS t (old_ap (old_k _) (old_pad f.ps.length o))
  exact SingleLink.outer fit (old_prefix t (old_u _) _) (SingleLink.outer fit g l)

theorem result (t : Three f) (s : f.swap = true) (h : High f) (r : R f%2 = 1) :
    (Fit f ∧ Nonempty (Turn f)) ∨ Complete (LastBlock.basis (SingleTail.row f)) := by
  have a : SingleCopy.allowed f := .inl s
  have e := SingleOuterB.parity s h
  rcases even a e (SingleOuterB.front s h) with m | done
  · have l : f.ps.length%2 = 0 := by omega
    rcases even a e (inside t s l h) with n | done
    · have j : f.qs.length%2 = 0 := by omega
      rcases even a e (spine s h) with d | done
      · have fit : Fit f := by simp [Fit,s,l,j]
        obtain ⟨_,o,w⟩ := odd e (5*f.rest.length+3) (by unfold R at r; omega)
        exact .inl ⟨fit,⟨⟨_,linked t fit j d o,turn t s l j w⟩⟩⟩
      exact .inr done
    exact .inr done
  exact .inr done

end FrontierResearch.SingleBSwap
