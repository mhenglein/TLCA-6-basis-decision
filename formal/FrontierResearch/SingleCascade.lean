import FrontierResearch.SingleCriterion

/-! The right-nested family C₀(x) = x and Cᵢ₊₁(x) = (x x) Cᵢ(x).
For h ≥ 7 the pair K, U a b x = b (a x) Cₕ(x) is complete.
A term t carrying the input has t t =β K. Consequently Cₕ(t) supplies
h copies of K, more than the cost of constructing and reading t. -/
namespace FrontierResearch.SingleCascade
open T SingleWire SingleLength
open SingleShape (Block dot)
open SingleSeries (pad)
open LastBlock (basis)
open SingleTail (shift)

def cascade : Nat → Block
  | 0 => dot
  | i+1 => .fork (.fork dot dot) (cascade i)

def form (h : Nat) : SingleTail.Form := ⟨true, [], [], cascade h, []⟩
def rule (h : Nat) : TriadRows.Row := SingleTail.row (form h)

theorem rule_eq (h : Nat) : rule h =
    .fork (.fork TriadRows.gr (.fork TriadRows.kr TriadRows.hole))
      (LastBlock.last (cascade h)) := rfl

variable {n : Nat}
abbrev U (h : Nat) : T n := u (rule h)
abbrev v (h : Nat) (a b : T n) := U h ⬝ a ⬝ b
def R (h : Nat) (x : T n) := SingleRetract.eval x (cascade h)

theorem next (h : Nat) (x : T n) : R (h+1) x = x ⬝ x ⬝ R h x := rfl

theorem act (h : Nat) (a b x : T n) :
    Conv (v h a b ⬝ x) (b ⬝ (a ⬝ x) ⬝ R h x) := by
  have t := SingleTail.run (form h) a b x
  exact zero t

theorem push {a b : T n} (e : Conv a b) (x : T n) : Conv (a ⬝ x) (b ⬝ x) :=
  .ap e (.refl _)

theorem arg (x : T n) {a b : T n} (e : Conv a b) : Conv (x ⬝ a) (x ⬝ b) :=
  .ap (.refl _) e

theorem extra (e : Added a i b) (x : T n) : Added a (i+1) (b ⬝ x) :=
  .push e (.refl _)

theorem shrink (h : Nat) (x : T n) (d : Nat) :
    Conv (R (h+1) (pad (d+2) x)) (pad d x) :=
  (push (k_two _ _) _).trans (k_two _ _)

def J (h : Nat) : T n := v h k (v h k (k ⬝ k))

theorem one (h : Nat) : Increases (J (n := n) (h+1)) 1 := by
  intro x
  have e : Conv (J (h+1) ⬝ x) (R (h+1) (k ⬝ x)) :=
    (act _ _ _ _).trans ((push (act _ _ _ _) _).trans
      ((push (push (k_two _ _) _) _).trans (k_two _ _)))
  exact .push (.same (k_two _ _)) e

abbrev A : T n := pad 5 k
def carrier (h : Nat) (y : T n) := v h (U h ⬝ (k ⬝ A)) (U h ⬝ y)
abbrev box (h : Nat) (c : T n) := carrier h (k ⬝ c)

theorem open_box (h : Nat) (c x : T n) :
    Conv (box h c ⬝ x) (x ⬝ A ⬝ R h c ⬝ R h (R h x)) := by
  have m : Conv (v h (k ⬝ A) x ⬝ c) (x ⬝ A ⬝ R h c) :=
    (act _ _ _ _).trans (push (arg _ (k_two _ _)) _)
  exact (act _ _ _ _).trans ((act _ _ _ _).trans
    (push ((arg _ (k_two _ _)).trans m) _))

theorem square (h : Nat) (c : T n) : Conv (box h c ⬝ box h c) k := by
  let t := box h c
  have e := (open_box h c t).trans (push (push (open_box h c A) _) _)
  exact remove 5 0 (x := k) (before
    (extra (extra (extra (extra (extra (.same (.refl A)) _) _) _) _) _) e)

theorem wrappers (h i : Nat) (c : T n) : Conv (R i (box h c)) (pad i (box h c)) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact .ap (square _ _) ih

/- First build the two fixed outer applications of the carrier. Every
additional call in the chain stores one K and leaves one surplus operand. -/
def base (h : Nat) : T n := v h k (k ⬝ k)
def chain (h : Nat) : Nat → T n
  | 0 => v h (U h) (v h (U h ⬝ (U h ⬝ (k ⬝ A))) (base h))
  | i+1 => v h k (chain h i)

theorem count (h i : Nat) (x : T n) :
    Added (k ⬝ R h (carrier h (pad i x))) (i+2) (chain h i ⬝ x) := by
  induction i generalizing x with
  | zero =>
    have b (y : T n) : Conv (base h ⬝ y) (k ⬝ R h y) :=
      (act _ _ _ _).trans (push (k_two _ _) _)
    exact .push (.push (.same (b _)) (act _ _ _ _)) (act _ _ _ _)
  | succ i ih =>
    have e := ih (k ⬝ x)
    rw [← show pad (i+1) x = pad i (k ⬝ x) from pad_add i 1 x] at e
    exact .push e (act _ _ _ _)

/-- The extra K from base and the d+2 from the cascade
consume exactly the d+3 operands produced by the chain. -/
theorem store (d : Nat) (x : T n) :
    Conv (chain (d+2) (d+1) ⬝ x) (box (d+2) (pad d x)) := by
  have e := count (d+2) (d+1) x
  have a := arg k (wrappers (d+2) (d+2) (pad d x))
  exact remove (d+3) 0 (shift a e)

def receiver (h : Nat) : T n := U h ⬝ (k ⬝ (k ⬝ k))
def D (s : Nat) : T n := v (s+5) (chain (s+5) (s+4)) (receiver (s+5))

/-- K in the receiver removes the next operand of the box.
The index s is the resulting depth. The rule uses h = s+5. -/
theorem projection (s : Nat) : Wraps (D (n := n) s) s := by
  intro x
  let h := s+5
  let c := pad (s+3) x
  let z := k ⬝ (k : T n)
  have a : Conv (D s ⬝ x) (box h c ⬝ z ⬝ R h (R h x)) :=
    (act _ _ _ _).trans ((act _ _ _ _).trans (push (.ap (store (s+3) x) (k_two _ _)) _))
  have b : Conv (D s ⬝ x) (R h c ⬝ R h (R h x)) :=
    a.trans ((push (open_box h c z) _).trans ((push (push (push (k_two _ _) _) _) _).trans
      (push (k_two _ _) _)))
  exact b.trans ((push (shrink (s+4) x (s+1)) _).trans (k_two _ _))

/- A second way to consume operands will be used at even h. The pair
B B takes one argument y and returns y with three further operands. -/
abbrev B (h : Nat) (x : T n) := U h ⬝ (U h ⬝ x)

theorem peel (h : Nat) (x y : T n) :
    Conv (B h x ⬝ B h x ⬝ y)
      (y ⬝ (x ⬝ v h x (R h y)) ⬝ R h (v h x (R h y)) ⬝ R h (R h y)) :=
  (act _ _ _ _).trans ((act _ _ _ _).trans (push (act _ _ _ _) _))

theorem layers (h j : Nat) (x : T n) :
    Added x (3*(j+1)+1) (R (j+1) (B h x)) := by
  induction j with
  | zero =>
    have e := (peel h x (B h x)).trans (push (act _ _ _ _) _)
    exact before (extra (extra (extra (extra (.same (.refl x)) _) _) _) _) e
  | succ j ih =>
    rw [show 3*(j+1+1)+1 = 3*(j+1)+1+3 by omega]
    exact before (extra (extra (extra ih _) _) _) (peel h x (R (j+1) (B h x)))

def F (h : Nat) : T n := v h (U h) (v h (U h) (v h k (U h)))

theorem many (j : Nat) : Increases (F (n := n) (j+1)) (3*(j+1)+4) := by
  intro x
  let h := j+1
  have e : Conv (F h ⬝ x)
      (R h (B h x) ⬝ B h x ⬝ R h (R h (U h ⬝ x)) ⬝ R h x) :=
    (act _ _ _ _).trans ((push (act _ _ _ _) _).trans
      ((push (push (act _ _ _ _) _) _).trans
        ((push (act _ _ _ _) _).trans (push (push (arg _ (k_two _ _)) _) _))))
  exact before (extra (extra (extra (layers h j x) _) _) _) e

/- Each constructed projection is a closed two-argument prefix of U.
Keep that witness so the final abstraction uses an exposed lambda. -/
def Depth (h d : Nat) :=
  ∃ p : T 1, Old (rule h) p ∧ Exposes (rule h) p ∧ Wraps p d

variable {h i d : Nat} {a b : T 1}

theorem old_v (ha : Old (rule h) a) (hb : Old (rule h) b) : Old (rule h) (v h a b) :=
  old_ap (old_ap (old_u _) ha) hb

theorem provide (ha : Old (rule h) a) (hb : Old (rule h) b) (w : Wraps (v h a b) d) :
    Depth h d := ⟨_,old_v ha hb,expose_u ha hb,w⟩

theorem old_J (h : Nat) : Old (rule h) (J (n := 1) h) :=
  old_v (old_k _) (old_v (old_k _) (old_ap (old_k _) (old_k _)))

theorem old_chain (h i : Nat) : Old (rule h) (chain (n := 1) h i) := by
  induction i with
  | zero =>
    exact old_v (old_u _) (old_v
      (old_ap (old_u _) (old_ap (old_u _) (SingleSeries.old_pad 6 (old_k _))))
      (old_v (old_k _) (old_ap (old_k _) (old_k _))))
  | succ i ih => exact old_v (old_k _) ih

theorem initial (s : Nat) : Depth (s+5) s :=
  provide (old_chain _ _) (old_ap (old_u _) (SingleSeries.old_pad 2 (old_k _))) (projection s)

theorem lower (s : Depth h (i+1+d)) (hb : Old (rule h) b) (e : Increases b i) :
    Depth h d := by
  obtain ⟨p,hp,_,w⟩ := s
  apply provide hp hb
  intro x
  exact remove (i+1) d (before (extra (e (pad (i+1+d) x)) _) ((act _ _ _ _).trans
    (push (arg b (w x)) _)))

theorem down (s : Depth (h+1) (2+d)) : Depth (h+1) d :=
  lower s (old_J _) (one h)

theorem lower_pairs (s : Depth (h+1) (2*i+d)) : Depth (h+1) d := by
  induction i with
  | zero => rw [Nat.mul_zero,Nat.zero_add] at s; exact s
  | succ i ih =>
    rw [show 2*(i+1)+d = 2+(2*i+d) by omega] at s
    exact ih (down s)

theorem up (s : Depth h d) (t : Depth h 3) : Depth h (d+2) := by
  obtain ⟨p,hp,_,w⟩ := s
  obtain ⟨q,hq,_,z⟩ := t
  apply provide hp hq
  intro x
  have e := (z (p ⬝ x)).trans (SingleTail.pad_conv (w x) 3)
  rw [← pad_add,show 3+d = 1+(d+2) by omega] at e
  exact remove 1 (d+2) (.push (.same e) (act _ _ _ _))

theorem raise_pairs (s : Depth h 3) (i : Nat) : Depth h (2*i+3) := by
  induction i with
  | zero => exact s
  | succ i ih =>
    rw [show 2*(i+1)+3 = 2*i+3+2 by omega]
    exact up ih s

theorem odd (i : Nat) : Depth (2*i+7) 2 :=
  lower_pairs (i := i) (initial (2*i+2))

/-- At even h first reach depth three. Raise that depth to 3h+7,
then use F and the last argument of the call to remove 3h+5. -/
theorem even (i : Nat) : Depth (2*i+8) 2 := by
  let h := 2*i+8
  have a : Depth h 3 := lower_pairs (i := i) (initial (2*i+3))
  have t := raise_pairs a (3*i+14)
  rw [show 2*(3*i+14)+3 = 3*h+4+1+2 by unfold h; omega] at t
  have f : Old (rule h) (F (n := 1) h) :=
    old_v (old_u _) (old_v (old_u _) (old_v (old_k _) (old_u _)))
  exact lower t f (many (2*i+7))

theorem two (h : Nat) (p : 7 ≤ h) : Depth h 2 := by
  let i := (h-7)/2
  have e : h = 2*i+7 ∨ h = 2*i+8 := by unfold i; omega
  rcases e with r | r
  · rw [r]; exact odd i
  · rw [r]; exact even i

theorem projection_closed (s : Depth h d) :
    Represents (basis (rule h)) (SingleDepth.target d) := by
  obtain ⟨p,_,e,w⟩ := s
  obtain ⟨q,t,v⟩ := close_under e (w (var none))
  have b := Last.closed (.tail _ (.head _)) t
  rw [show (Last.shut : V 0 → T 0) = (fun i => var (id i)) by
    funext i; exact Empty.elim i,sub_renaming,ren_id] at b
  exact ⟨q,b,v⟩

/-- For all h ≥ 7, K and U a b x = b (a x) Cₕ(x) form a basis
for closed untyped β-conversion. -/
theorem complete (h : Nat) (p : 7 ≤ h) : Complete (basis (rule h)) :=
  (SingleCriterion.criterion (form h)).mpr ⟨.inl rfl,projection_closed (two h p)⟩

end FrontierResearch.SingleCascade
