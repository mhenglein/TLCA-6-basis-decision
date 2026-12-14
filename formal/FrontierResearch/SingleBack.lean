import FrontierResearch.SingleInitial

/-! A phase exposes its input with a specified change of arity. D is indexed by the number of nonfinal steps. -/
namespace FrontierResearch.SingleBack
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck

def D (s : Spec) (e : Nat) : Nat → T 1
  | 0 => pad (M s-1+e) k
  | i+1 => pad (M s) (op s ⬝ D s e i)

theorem closed (s : Spec) (e i : Nat) : ok s (D s e i) := by
  induction i with
  | zero => exact SingleSeries.old_pad _ (old_k _)
  | succ i ih => exact SingleSeries.old_pad _ (old_ap (old_u _) ih)

theorem finalPair (s : Spec) (y v : T 1) : ∃ l : Terms,
    add s y v = l ++ [y,y] ∧ l.length = M s-1 := by
  refine ⟨copies y s.m ++ iter y v s.J :: copies y (s.R-2),?_,?_⟩
  · rw [add,ends,List.append_assoc,List.cons_append]
  · have := s.two
    rw [List.length_append,List.length_cons,size,size,M]
    omega

theorem lastStep (s : Spec) (y v w : T 1) (t : Terms) (e : Nat) (he : e ≤ 1) :
    ∃ l : Terms, l.length+e = t.length+1 ∧
      Conv (app (op s ⬝ y) (D s e 0 :: v :: w :: t)) (app y l) := by
  obtain ⟨a,h,r⟩ := finalPair s y v
  have q := reduce s y (D s e 0) v (w :: t)
  rw [h] at q
  match e with
  | 0 =>
    rw [append] at q
    refine ⟨w :: t,rfl,q.trans (lift ?_ (w :: t))⟩
    exact (pairEnd (p := k) y r).trans (k_two y y)
  | 1 =>
    refine ⟨t,rfl,q.trans ?_⟩
    have u := skip k (s := a ++ [y]) (d := M s-1+1)
      (by rw [List.length_append,r]; rfl) (y :: w :: t)
    rw [List.append_assoc] at u ⊢
    exact u.trans (lift (k_two y w) t)
  | _+2 => contradiction

theorem dropHead (s : Spec) (a y v w : T 1) :
    Conv (op s ⬝ y ⬝ pad (M s) (op s ⬝ a) ⬝ v ⬝ w)
      (app y (add s a w)) := by
  have q : Conv (op s ⬝ y ⬝ pad (M s) (op s ⬝ a) ⬝ v) (op s ⬝ a ⬝ y) :=
    (SingleGrid.step s.toCounts s.m _ _ _).trans
      (leave (endAdd s y v) (sum s y v).symm)
  exact (Conv.ap q (.refl _)).trans (SingleGrid.step s.toCounts s.m _ _ _)

theorem applyD (s : Spec) (e : Nat) (he : e ≤ 1) (i : Nat) (y : T 1)
    (t : Terms) (h : 2 ≤ t.length) :
    ∃ l : Terms, l.length+1+e = t.length + i*(M s-2) ∧
      Conv (app (iter (op s) y (i+1)) (D s e i :: t)) (app y l) := by
  induction i generalizing t with
  | zero =>
    obtain ⟨v,w,t,rfl⟩ := two h
    obtain ⟨l,a,b⟩ := lastStep s y v w t e he
    exact ⟨l,by rw [Nat.zero_mul,List.length_cons,List.length_cons]; omega,b⟩
  | succ i ih =>
    obtain ⟨v,w,t,rfl⟩ := two h
    let a := D s e i
    have u := take (dropHead s a (iter (op s) y (i+1)) v w) t
    have r := congrArg List.length (start s a w)
    rw [sum,List.length_cons] at r
    rw [start,List.cons_append] at u
    have b := three s
    obtain ⟨l,q,f⟩ := ih ((copies a (s.m-1) ++ iter a w s.J :: copies a s.R) ++ t)
      (by rw [List.length_append]; omega)
    rw [List.length_append] at q
    exact ⟨l,by rw [List.length_cons,List.length_cons,Nat.succ_mul]; omega,u.trans f⟩

open SingleLine (send controls)

def top (s : Spec) (e : Nat) := op s ⬝ D s e (s.J-1)
def phase (s : Spec) (e : Nat) := op s :: (copies k (M s) ++ [top s e])
def delta (s : Spec) := s.J * (M s-2)

theorem perform (s : Spec) (e : Nat) (he : e ≤ 1) (y : T 1) (t : Terms) (h : 3 ≤ t.length) :
    ∃ l : Terms, l.length + M s + e = t.length + delta s ∧
      Conv (app (send s.J (phase s e) y) t) (app y l) := by
  obtain ⟨v,t,rfl⟩ := nonempty (l := t) (by omega)
  rw [List.length_cons] at h
  obtain ⟨l,q,f⟩ := applyD s e he (s.J-1) y t (by omega)
  have mh := three s
  have j := s.one
  have r : delta s = (s.J-1)*(M s-2) + (M s-2) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel j]; rfl
  rw [Nat.sub_add_cancel j] at f
  rw [phase,send,SingleLine.forward,SingleLine.pads,send,send,app]
  refine ⟨l,by rw [List.length_cons,r]; omega,?_⟩
  exact (lift (SingleInitial.phase s (D s e (s.J-1)) _ v) t).trans f

theorem controlsPhase (s : Spec) (e : Nat) : controls s.R (phase s e) =
    copies (top s e) s.R ++ copies k (M s*s.R) ++ copies (op s) s.R := by
  rw [phase,controls,SingleLine.reverse,SingleLine.repeats,controls,controls,List.nil_append]

theorem known (s : Spec) (e : Nat) : SingleLine.Valid (row s.toCounts s.m) (phase s e) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | v
  · exact old_u _
  rcases List.mem_append.mp v with u | u
  · exact (List.mem_replicate.mp u).2.symm ▸ old_k _
  · have := List.mem_singleton.mp u
    exact this.symm ▸ old_ap (old_u _) (closed s e _)

end FrontierResearch.SingleBack
