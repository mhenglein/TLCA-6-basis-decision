import FrontierResearch.SingleRackStart
import FrontierResearch.SingleWordAdjust

/-! At the last A, retain the shape of the selector. Its payload acts on one trigger. The preceding layers can also be removed on the exit path. -/
namespace FrontierResearch.SingleRackLayer
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleOneTail (Route base term)
open SingleOneRamp (Lift)
open SingleLength (Added merge Increases)
open SingleSeries (old_pad)
variable {w : Word} {a0 : Option Word}

def Trigger (p : T 1) (n : Nat) := ∀ x y, Added x (n+1) (p ⬝ x ⬝ y)

theorem lifted (h : s.m=1) (e : Route a0 (.L w)) :
    ∃ g, ∀ {p : T 1} {i : Nat}, Good s p → Increases p i → ∃ q l, Good s q ∧ Trigger q l ∧
      ∀ (x y : T 1) {n}, 2 ≤ n → Added (term s (.L w) x ⬝ pad (M s) q) n y →
        Added (U s ⬝ base s a0 x ⬝ pad (M s) p) (n+g) y := by
  cases e with
  | resume =>
    refine ⟨0,fun {p} {i} b u => ⟨p,i,b,fun x _ => .push (u x) (.refl _),?_⟩⟩
    exact fun _ _ _ _ k => k
  | single e =>
    obtain ⟨g,r⟩ := SingleOneRamp.lift h e
    refine ⟨M s-1-1+g,?_⟩
    intro p i o _
    obtain ⟨q,b,f⟩ := r (old_pad (M s) o)
    refine ⟨U s ⬝ q,M s,old_ap (old_u _) b,?_,?_⟩
    · intro x y
      have u := SingleOneLoad.full h .start q x y
      rw [load,lefts,rights,Nat.one_mul] at u
      exact u
    intro x y n t k
    rw [← Nat.add_assoc]
    exact f x y (by omega) (SingleOneRamp.next h (SingleOneLayer.single s _) (Nat.le_refl 1) x q y t k)

def fuel (s : Spec) := B s+3*M s-3

theorem exitAt (h : s.m=1) (e : Route a0 (.L w))
    (b : ∀ x : T 1, Added x i (base s a0 x)) :
    ∃ q n, Good s q ∧ ∀ x y : T 1, Added (term s w x ⬝ q) (fuel s) y → Added x n y := by
  cases e with
  | resume =>
    refine ⟨k,i+(1+fuel s),old_k _,fun x y u => ?_⟩
    exact merge (b x) (merge (.push (.same (.refl _)) (.refl _)) u)
  | single e =>
    obtain ⟨g,r⟩ := SingleOneRamp.lift h e
    obtain ⟨q,o,f⟩ := r (old_pad (M s) (old_k (row s) (n := 0)))
    refine ⟨q,i+(fuel s+g-2),o,fun x y u => ?_⟩
    have m : 2 ≤ fuel s := by unfold fuel B M;omega
    have z := f x y m u
    rw [show fuel s+g=fuel s+g-2+1+1 by omega] at z
    obtain ⟨a,t⟩ := SingleLength.strip z
    obtain ⟨v,j⟩ := SingleLength.strip (SingleTail.shift (select s _ _ _) t)
    exact merge (b x) (SingleTail.shift (k_two _ _) j)

end FrontierResearch.SingleRackLayer
