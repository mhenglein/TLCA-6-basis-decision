import FrontierResearch.SingleSurplus

/-! A delayed exchange consumes a prescribed number of additional
operands. It will also undo extra copies in the composition construction. -/
namespace FrontierResearch.SingleDelay
open T SingleWire SingleLength SingleMany SingleDepth
open SingleSeries (pad list iter old_pad)
open TriadRows (Row)

theorem stock (m j r i : Nat) (a y s : T n) :
    ∃ z, Added y ((i+1)*(m+r+1)) z ∧
      Conv (iter (u (rule m j r) ⬝ a) y (i+1) ⬝ s) (z ⬝ a) := by
  induction i generalizing s with
  | zero =>
    rw [Nat.one_mul,show m+r+1 = 1+m+r by omega]
    exact ⟨_,more (extend (fun _ => .push (.same (.refl _)) (.refl _)) m a (iter a s j)) a r,
      act m j r a y s⟩
  | succ i ih =>
    let p := iter (u (rule m j r) ⬝ a) y (i+1)
    have v (b : T n) : Added y ((i+1)*(m+r+1)+1) (p ⬝ b) := by
      obtain ⟨z,h,e⟩ := ih b
      exact .push h e
    rw [Nat.succ_mul (i+1),show (i+1)*(m+r+1)+(m+r+1) = (i+1)*(m+r+1)+1+m+r by omega]
    exact ⟨_,more (extend v m a (iter a s j)) a r,act m j r a p s⟩

theorem one (m j r : Nat) (a x s : T n) :
    Conv (iter (u (rule m (j+1) r) ⬝ a) (pad ((j+1)*(m+r+1)) x) (j+1) ⬝ s) (x ⬝ a) := by
  obtain ⟨z,h,e⟩ := stock m (j+1) r j a (pad ((j+1)*(m+r+1)) x) s
  exact e.trans (.ap (zero (cancel _ 0 h)) (.refl _))

def Delayed (p : Nat) (L : T n → T n) :=
  ∀ a x y, Conv (list (L a ⬝ x) y p) (x ⬝ a)

def flip (m j r : Nat) (d e a : T n) :=
  call m j r d (call m j r (u (rule m j r) ⬝ a) e)

theorem linear {d e : T (n+1)} (hd : Old (rule m j r) d) (he : Old (rule m j r) e) :
    Context (rule m j r) (flip m j r d e) :=
  nest (f := call m j r d) (g := fun a => call m j r (u (rule m j r) ⬝ a) e)
    (SingleMany.linear hd)
    (.right (old_pad m he) (.left (old_u _) (.left (old_u _) .hole)))

theorem action {d e : T n} (h : Wraps d (m+r+1)) (w : Wraps e (r+r+1+p)) :
    Delayed p (flip m (j+1) r d e) := by
  intro a x y
  let c := rule m (j+1) r
  let t := u c ⬝ a
  let z := iter t (pad ((j+1)*(m+r+1)) x) (j+1)
  have q := (Conv.ap (.refl (call m (j+1) r t e)) (nested h x (j+1))).trans (run _ _ _ _ _ _)
  have b : Added (pad (r+r+1+p) z) (r+1)
      (call m (j+1) r t e ⬝ iter d x (j+1)) :=
    before (operands _ _ _) (q.trans (carry (w z) t (r+1)))
  have s := more (before (more b d (r+1)) (run m _ _ _ _ x)) y p
  rw [show r+1+(r+1)+p = r+r+1+p+1 by omega] at s
  obtain ⟨v,e⟩ := strip (cancel (r+r+1+p) 1 s)
  exact (zero e).trans (one m j r a x v)

theorem exchange (all : ∀ d, Has (rule m (j+1) r) n d) (p : Nat) :
    ∃ L : T (n+1) → T (n+1), Context (rule m (j+1) r) L ∧ Delayed p L := by
  obtain ⟨d,hd,h⟩ := all (m+r+1)
  obtain ⟨e,he,w⟩ := all (r+r+1+p)
  exact ⟨_,linear hd he,action h w⟩

def front (m r : Nat) (L : T n → T n) (a : T n) := L (pad (m+r+1) a)

theorem head_context {L : T (n+1) → T (n+1)} (l : Context c L) (m r : Nat) :
    Context c (front m r L) := SinglePeel.linear l (m+r)

/-- p unused operands, followed by the one input to U. -/
theorem peel {L : T n → T n} (e : Delayed p L) (m j r : Nat) (a x z : T n) :
    Conv (list (front m r L a ⬝ (u (rule m j r) ⬝ x)) z (p+1)) (a ⬝ x) :=
  (Conv.ap (e _ _ _) (.refl _)).trans (select m j r x a z)

end FrontierResearch.SingleDelay
