import FrontierResearch.SingleWordChain

/-! Delayed exchange removes a U from the argument handed to an arbitrary receiver. Each actual trigger comes from a nonempty stack. -/
namespace FrontierResearch.SingleWordPeel
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U sigma)
open SingleWordLoad (finish final)
open SingleWordChain (Known Delay Sends controls)
open SingleSeries (old_pad)
open SingleTail (shift)
variable {s : Spec} {w : Word}

def Pass (s : Spec) (f : T 3 → T 3) (l : Nat) := ∀ {p}, Known s p →
  ∃ q, Known s q ∧ ∀ {x y}, Added (q ⬝ x) l y → Conv y (p ⬝ f x)

structure Supply (s : Spec) : Prop where
  flip : ∀ l, Delay s l
  pack : ∀ t, Sends s (J s*t) (controls s)

theorem positive (s : Spec) : 1 ≤ controls s :=
  Nat.le_trans (show 1 ≤ R s from Nat.succ_pos _)
    (Nat.le_mul_of_pos_left _ (SingleSpelling.positive _))

def layer (s : Spec) (w : Word) (i : Nat) (x : T 3) := iter (U s) (sigma s w x) i

theorem peel (v : Supply s) (l : Nat) (h : 1 ≤ l) {p} (o : Known s p) :
    ∃ q, Known s q ∧ ∀ {x y}, Added (q ⬝ (U s ⬝ x)) l y → Conv y (p ⬝ x) := by
  obtain ⟨q,a,e⟩ := v.flip (l-1) (old_pad (M s) o)
  refine ⟨q,a,fun {x y} t => ?_⟩
  rw [show l = l-1+1 by omega] at t
  cases t with
  | push j r => exact r.trans ((Conv.ap (e j) (.refl _)).trans (select s x p _))

theorem first (v : Supply s) (e : s.w = finish w (j+1)) (l : Nat) :
    Pass s (layer s w j) l := by
  intro p o
  obtain ⟨q,a,r⟩ := peel v (R s+l) (by unfold R;omega) o
  refine ⟨_,allowed (old_u _) a,fun {x y} t => ?_⟩
  have z := merge (give s (U s) q x) t
  rw [e,final] at z
  exact r z

theorem pack (v : Supply s) {b} (o : Known s b) :
    ∃ q, Known s q ∧ ∀ x, Added (b ⬝ x) (controls s) (q ⬝ x) := by
  obtain ⟨q,a,e⟩ := v.pack 0 o
  rw [Nat.mul_zero] at e
  exact ⟨q,a,e⟩

theorem step (v : Supply s) (h : ∀ l, Pass s (layer s w (i+1)) l) (l : Nat) :
    Pass s (layer s w i) l := by
  intro p o
  have j := positive s
  obtain ⟨b,a,e⟩ := peel v 1 (Nat.le_refl _) o
  obtain ⟨u,g,k⟩ := h (controls s+l-1) a
  obtain ⟨q,t,z⟩ := pack v g
  refine ⟨q,t,fun {x y} r => ?_⟩
  have m := merge (z x) r
  rw [show controls s+l = controls s+l-1+1 by omega] at m
  cases m with
  | push m f => exact e (.push (.same (k m)) f)

theorem pass (v : Supply s) (e : s.w = finish w (j+1)) (b : i ≤ j) :
    ∀ l, Pass s (layer s w i) l := by
  suffices ∀ t i, j=i+t → ∀ l, Pass s (layer s w i) l from this (j-i) i (by omega)
  intro t
  induction t with
  | zero =>
    intro i h
    rw [Nat.add_zero] at h
    subst i
    exact first v e
  | succ t ih => exact fun i h => step v (ih (i+1) (by omega))

theorem repeatPass (v : Supply s) (e : s.w = finish w (j+1))
    {f : T 3 → T 3} (h : ∀ l, Pass s (fun x => f (sigma s w x)) l)
    (z : ∀ x : T 3, Added x t (sigma s w x)) (i : Nat) :
    ∃ g : T 3 → T 3, (∀ x, Added x ((i+1)*t) (g x)) ∧ ∀ l, Pass s (fun x => f (g x)) l := by
  induction i with
  | zero =>
    rw [Nat.one_mul]
    exact ⟨_,z,h⟩
  | succ i ih =>
    obtain ⟨g,a,p⟩ := ih
    rw [Nat.succ_mul,Nat.add_comm]
    refine ⟨fun x => g (sigma s w x),fun x => merge (z x) (a _),?_⟩
    intro l b o
    obtain ⟨q,t,r⟩ := p 0 o
    obtain ⟨u,d,k⟩ := pass v e (Nat.zero_le _) l t
    exact ⟨u,d,fun y => (k y).trans (r (.same (.refl _)))⟩

theorem recover (v : Supply s) (e : s.w = finish w (j+1))
    {f : T 3 → T 3} (h : ∀ l, Pass s (fun x => f (sigma s w x)) l)
    (pres : ∀ {a b}, Conv a b → Conv (f a) (f b))
    (z : ∀ x : T 3, Added x t (sigma s w x)) (l : Nat) : Pass s f l := by
  intro b o
  obtain ⟨g,a,p⟩ := repeatPass v e h z (J s-1)
  have j : 1 ≤ J s := SingleSpelling.positive _
  rw [show J s-1+1=J s by omega] at a
  obtain ⟨q,d,r⟩ := p (controls s+l) o
  obtain ⟨u,y,k⟩ := v.pack t d
  refine ⟨u,y,fun {x y} s' => ?_⟩
  have q := r (merge (k x) s')
  have eq := zero (cancel (J s*t) 0 (a (pad (J s*t) x)))
  exact q.trans (.ap (.refl _) (pres eq))

theorem unchanged (v : Supply s) (e : s.w = finish w (j+1))
    (z : ∀ x : T 3, Added x t (sigma s w x)) (l : Nat) : Pass s id l :=
  recover v e (pass v e (Nat.zero_le _)) (fun g => g) z l

theorem wrap (v : Supply s) (e : s.w = finish w (j+1))
    (z : ∀ x : T 3, Added x t (sigma s w x)) (l : Nat) : Pass s (fun x => U s ⬝ x) l := by
  refine recover v e ?_ (fun g => .ap (.refl _) g) z l
  cases j with
  | succ j => exact pass v e (Nat.succ_le_succ (Nat.zero_le _))
  | zero =>
    intro i b o
    obtain ⟨q,a,r⟩ := unchanged v e z (R s+i) o
    refine ⟨_,allowed (old_u _) a,fun {x y} h => ?_⟩
    have g := merge (give s (U s) q x) h
    rw [e,final] at g
    exact r g

end FrontierResearch.SingleWordPeel
