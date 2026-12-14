import FrontierResearch.SingleOneRamp

/-! Two consecutive gains for a mixed sequence. The outer phase works on exactly one trigger, and on none if the word ends in LD. -/
namespace FrontierResearch.SingleOneGain
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleOneTail (Route base term)
open SingleOneLoad (C stock noTrigger)
open SingleOneRamp (Lift endK endUK)
open SingleBalance (Balanced)
open SingleHot (HasD)
open SingleSeries (old_pad)

structure Data (s : Spec) where
  a : Option Word
  t : Nat
  g : Nat
  d : Nat
  one : s.m = 1
  route : Route a s.w
  hasD : HasD s.w
  balance : Balanced s.w (d+1)
  adds : ∀ {n} (x : T n), Added x t (base s a x)
  lift : Lift s a s.w g

theorem choose (h : s.m = 1) (e : Route a s.w) (j : HasD s.w) (b : Balanced s.w (d+1)) :
    Nonempty (Data s) := by
  obtain ⟨t,f⟩ := SingleOneTail.appends h j a
  obtain ⟨g,u⟩ := SingleOneRamp.lift h e
  exact ⟨⟨a,t,g,d,h,e,j,b,f,u⟩⟩

def phase (s : Spec) (p x : T n) := spell (U s ⬝ p) (term s s.w x) s.w
def small (v : Data s) := C s+v.g-2+v.t+R s

theorem large (v : Data s) : 5 ≤ C s := by
  obtain ⟨h,d⟩ := SingleOneTail.count v.hasD v.route
  have i := Nat.mul_le_mul h (show 2 ≤ M s by have := v.one;unfold M;omega)
  unfold C load
  omega

def Gain (s : Spec) (p : T n) (i : Nat) :=
  (∀ x y, Added x (i+1) (phase s p x ⬝ y)) ∧
  (∀ {w}, s.w = .D (.L w) → ∀ x, Added x i (phase s p x))

def Terminal (v : Data s) (p : T n) (j : Nat) :=
  ∀ x y i, 2 ≤ i → Added (U s ⬝ base s v.a x ⬝ p) i y →
    Added x (i-1+v.t+R s+j) y

theorem lasts (v : Data s) (j : Nat) (z : j ≤ 1) (n : Nat) :
    ∃ p : T (n+1), Old (row s) p ∧ Terminal v p j := by
  match j with
  | 0 =>
    refine ⟨k,old_k _,fun x y i b h => ?_⟩
    rw [show i-1+v.t+R s+0=v.t+(i-1+R s) by omega]
    exact merge (v.adds x) (endK v.one (by omega) h)
  | 1 =>
    refine ⟨_,old_pad (M s) (old_ap (old_u _) (old_k _)),fun x y i b h => ?_⟩
    rw [show i-1+v.t+R s+1=v.t+(i-1+M s) by have := v.one;unfold M R;omega]
    exact merge (v.adds x) (endUK b h)
  | _+2 => exfalso;omega

theorem gains (v : Data s) (j : Nat) (z : j ≤ 1) (n : Nat) :
    ∃ p : T (n+1), Old (row s) p ∧ Gain s p (small v+j) := by
  obtain ⟨p,o,u⟩ := lasts v j z n
  obtain ⟨q,r,h⟩ := v.lift o
  have b := large v
  refine ⟨q,r,?_,?_⟩
  · intro x y
    rw [show small v+j+1=C s+v.g-1+v.t+R s+j by unfold small;omega]
    exact u x _ _ (by omega) (h x _ (i := C s) (by omega) (stock v.one _ q _ y))
  · intro w eq x
    rw [show small v+j=C s-1+v.g-1+v.t+R s+j by unfold small;omega]
    exact u x _ _ (by omega) (h x _ (i := C s-1) (by omega) (noTrigger v.one eq q _))

end FrontierResearch.SingleOneGain
