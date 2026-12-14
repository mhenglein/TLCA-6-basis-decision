import FrontierResearch.SingleWordShift

/-! Use a projector once, then identities to allocate the number of controls independently of the amount of padding. Work with two older names and one fresh argument. -/
namespace FrontierResearch.SingleWordChain
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load finish last)
open SingleBalance (Balanced)
open SingleTail (shift)
open SingleDepth (Has)

abbrev Known (s : Spec) := Old (n := 2) (row s)
def All (s : Spec) := ∀ d, Has (row s) 2 d

variable {s : Spec} {a b p x y : T 3} {w : Word}

theorem inc (u : Increases a i) (x : T 3) (w : Word) :
    Added x (lefts w*i+rights w) (spell a x w) := by
  induction w with
  | start => rw [lefts,rights,Nat.one_mul];exact u _
  | L w ih =>
    rw [lefts,rights,Nat.succ_mul,Nat.add_right_comm]
    exact merge ih (u _)
  | D w ih => exact .push ih (.refl _)

theorem identity (q : Wraps a 0) (x : T 3) (w : Word) : Added x (rights w) (spell a x w) := by
  have h := inc (i := 0) (a := a) (fun t => .same (q t)) x w
  rw [Nat.mul_zero,Nat.zero_add] at h
  exact h

def Sends (s : Spec) (t l : Nat) := ∀ {b}, Known s b →
  ∃ p, Known s p ∧ ∀ x, Added (b ⬝ pad t x) l (p ⬝ x)

theorem chain (g : Balanced s.w d) (u : All s) (j h t : Nat)
    (e : J s*h+d = j*D s+t) : Sends s t ((j+1)*R s) := by
  induction j generalizing t with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add] at e
    rw [Nat.one_mul]
    intro b o
    obtain ⟨a,v,f⟩ := u (h+1)
    refine ⟨_,allowed v o,fun x => ?_⟩
    rw [← e]
    exact shift (.ap (.refl _) (padded g f x)) (give s a b x)
  | succ j ih =>
    rw [Nat.succ_mul] at e
    rw [Nat.succ_mul (j+1),Nat.add_comm]
    intro b o
    obtain ⟨a,v,f⟩ := u 0
    obtain ⟨p,l,k⟩ := ih (D s+t) (by omega) (allowed v o)
    refine ⟨p,l,fun x => ?_⟩
    have z := remove (D s) t (identity f (pad (D s+t) x) s.w)
    exact merge (shift (.ap (.refl _) z) (give s _ _ _)) (k x)

def controls (s : Spec) := J s*R s

theorem pack (g : Balanced s.w d) (u : All s) (v : 1 ≤ D s) (t : Nat) :
    Sends s (J s*t) (controls s) := by
  have j : 1 ≤ J s := positive _
  have i : J s = D s+d := weight g
  have e : J s*(D s+t-1)+d = (J s-1)*D s+J s*t := by
    have p := Nat.mul_succ (J s) (D s+t-1)
    rw [Nat.succ_eq_add_one,show D s+t-1+1 = D s+t by omega,Nat.mul_add] at p
    have q := Nat.succ_mul (J s-1) (D s)
    rw [Nat.succ_eq_add_one,show J s-1+1 = J s by omega] at q
    omega
  intro b o
  have f := chain g u _ _ _ e o
  rw [show J s-1+1 = J s by omega] at f
  exact f

theorem exchangePad (g : Balanced s.w d) (u : All s) (j : 2 ≤ J s) :
    Sends s (load s s.w) ((J s-1)*R s) := by
  have i : J s = D s+d := weight g
  have e : J s*(M s+D s-1)+d = (J s-2)*D s+load s s.w := by
    have v : 1 ≤ M s := Nat.succ_pos _
    have p := Nat.mul_succ (J s) (M s+D s-1)
    rw [Nat.succ_eq_add_one,show M s+D s-1+1 = M s+D s by omega,Nat.mul_add] at p
    have q := Nat.succ_mul (J s-1) (D s)
    rw [Nat.succ_eq_add_one,show J s-1+1 = J s by omega] at q
    have r := Nat.succ_mul (J s-2) (D s)
    rw [Nat.succ_eq_add_one,show J s-2+1 = J s-1 by omega] at r
    change _ = _+(J s*M s+D s)
    omega
  intro b o
  have f := chain g u _ _ _ e o
  rw [show J s-2+1 = J s-1 by omega] at f
  exact f

def Delay (s : Spec) (l : Nat) := ∀ {a}, Known s a →
  ∃ p, Known s p ∧ ∀ {x y}, Added (p ⬝ x) l y → Conv y (x ⬝ a)

theorem delay (h : 2 ≤ s.m) (e : s.w = finish w (j+1)) (g : Balanced s.w d)
    (u : All s) (l : Nat) : Delay s l := by
  intro a o
  have J2 : 2 ≤ J s := by unfold J;rw [e];exact SingleWordLoad.two w j
  have tail (x y : T 3) :
      Conv (spell (U s ⬝ a) (pad (load s s.w) x) s.w ⬝ y) (x ⬝ a) := by
    rw [e,finish]
    obtain ⟨t,r,v⟩ := last h (finish w j) (pad (load s (.L (finish w j))) x) a y
    exact v.trans (.ap (zero (cancel _ 0 r)) (.refl _))
  let z := R s+((J s-1)*R s+l)-1
  obtain ⟨b,q,f⟩ := u z
  obtain ⟨p,v,k⟩ := exchangePad g u J2 (allowed (old_ap (old_u _) o) q)
  refine ⟨p,v,fun {x y} t => ?_⟩
  have m := merge (give s (U s ⬝ a) b (pad (load s s.w) x)) (merge (k x) t)
  rw [show R s+((J s-1)*R s+l) = z+1 by unfold z R;omega] at m
  obtain ⟨w,j⟩ := strip (cancel z 1 (shift (f _) m))
  exact (zero j).trans (tail x w)

end FrontierResearch.SingleWordChain
