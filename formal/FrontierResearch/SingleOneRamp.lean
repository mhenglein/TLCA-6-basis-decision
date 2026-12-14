import FrontierResearch.SingleOnePass

/-! Stack enough arguments to pass a selector through any number of L or LD layers. At the last layer either length of two consecutive outputs is available. -/
namespace FrontierResearch.SingleOneRamp
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleOneTail (Route base term)
open SingleOneLayer (Pick)
open SingleOnePass (take)
open SingleSeries (old_pad)
open SingleTail (shift)
variable {a : Option Word} {w v : Word}

def Lift (s : Spec) (a : Option Word) (w : Word) (g : Nat) :=
  ∀ {n : Nat} {p : T (n+1)}, Old (row s) p → ∃ q, Old (row s) q ∧
    ∀ (x y : T (n+1)) {i}, 2 ≤ i → Added (term s w x ⬝ q) i y →
      Added (U s ⬝ base s a x ⬝ p) (i+g) y

theorem next (h : s.m = 1) (u : Pick s w v b l) (e : l ≤ 1)
    (x p y : T n) (k : 2 ≤ i) (d : Added (term s w x ⬝ pad b (U s ⬝ p)) i y) :
    Added (term s v x ⬝ p) (i+(M s-1-l)) y := by
  rw [show i=l+(i-l-1+1) by omega] at d
  obtain ⟨z,j,t⟩ := take d
  obtain ⟨q,r⟩ := strip (shift (u _ _ _ j) t)
  rw [show i+(M s-1-l) = M s+(i-l-1) by unfold M;omega]
  exact merge (SingleOneLoad.first h p _ q) r

theorem more (h : s.m = 1) (u : Pick s w v b l) (e : l ≤ 1)
    (g : Lift s a v i) : Lift s a w (M s-1-l+i) := by
  intro n p o
  obtain ⟨q,j,r⟩ := g o
  refine ⟨_,old_pad b (old_ap (old_u _) j),fun x y {i'} k e' => ?_⟩
  rw [← Nat.add_assoc]
  exact r x y (by omega) (next h u e x q y k e')

theorem lift (h : s.m = 1) (e : Route a w) : ∃ g, Lift s a w g := by
  induction e with
  | start | resume => exact ⟨0,fun o => ⟨_,o,fun _ _ _ _ j => j⟩⟩
  | single _ ih =>
    obtain ⟨i,g⟩ := ih
    exact ⟨_,more h (SingleOneLayer.single s _) (Nat.le_refl 1) g⟩
  | both r ih =>
    obtain ⟨i,g⟩ := ih
    obtain ⟨b,u⟩ := SingleOneLayer.both h r
    exact ⟨_,more h u (Nat.zero_le _) g⟩

variable {x y p : T n}

theorem final (e : Increases p l) (k : 1 ≤ i)
    (d : Added (U s ⬝ x ⬝ pad (M s) p) i y) : Added x (i-1+l) y := by
  rw [show i=i-1+1 by omega] at d
  obtain ⟨q,r⟩ := strip d
  rw [Nat.add_comm]
  exact merge (e x) (shift (select s _ _ _) r)

theorem endK (h : s.m=1) (k0 : 1 ≤ i) (d : Added (U s ⬝ x ⬝ k) i y) :
    Added x (i-1+R s) y := by
  rw [show i=i-1+1 by omega] at d
  obtain ⟨q,r⟩ := strip d
  have e := act s x k q
  rw [h] at e
  rw [Nat.add_comm]
  exact merge (SingleMany.operands _ _ _)
    (shift (e.trans (SingleMany.carry (k_two _ _) _ _)) r)

theorem endUK (k0 : 2 ≤ i) (d : Added (U s ⬝ x ⬝ pad (M s) (U s ⬝ k)) i y) :
    Added x (i-1+M s) y := by
  rw [show i=i-2+1+1 by omega] at d
  obtain ⟨q,r⟩ := strip d
  obtain ⟨b,t⟩ := strip (shift (select s _ _ _) r)
  have g := act s k x b
  have f := SingleMany.more (Added.push (a := spell k b s.w) (SingleMany.operands x k s.m) (.refl _)) k (R s)
  rw [show i-1+M s = s.m+1+R s+(i-2) by unfold M R;omega]
  exact merge (before f g) t

end FrontierResearch.SingleOneRamp
