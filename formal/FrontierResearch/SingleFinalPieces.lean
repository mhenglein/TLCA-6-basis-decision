import FrontierResearch.SingleFinalWidth

/-! An LD layer ends with two copies of its predecessor. Use one to pass a parameter or both to recover the predecessor. -/
namespace FrontierResearch.SingleFinalPieces
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleOneTail (Route term base)
variable {w : Word} {a0 : Option Word}
open SingleFinalWidth (Used cap level scale)
open SingleLength (Added merge)

open SingleOneLayer (Holds)

theorem hold (h : s.m=1) (v : Route a0 w) :
    Holds s w (J s*level s w+D s+1) := by
  induction v with
  | start | resume | single =>
    intro n x y z
    exact SingleOneLoad.full h s.w _ y z
  | @both a w _ ih =>
    have m : R s+s.r+2=B s := by unfold B R M;omega
    have u {n : Nat} (x : T n) : SingleLength.Increases (term s (.D (.L w)) x) (level s (.D (.L w))) := by
      intro y
      obtain ⟨_,t,k⟩ := SingleOneLayer.endB h ih x y
      rw [level,scale,show J s*level s w+D s+B s =
        J s*level s w+D s+1+R s+s.r+1 by omega]
      exact .push t k
    exact fun {_} x y _ => .push (SingleOneLayer.inc (u x) y s.w) (.refl _)

theorem lastTwo (h : s.m=1) (r : 2 ≤ R s) (v : Route a0 w) (x y : T 1) :
    ∃ z, Added y (scale s (level s w)-2) z ∧
      Conv (term s (.D (.L w)) x ⬝ y) (z ⬝ term s w x ⬝ term s w x) := by
  let a := term s w x
  have u := SingleOneLayer.call h a y
  have b := hold h v x y a
  let n := R s+s.r-2
  rw [show R s+s.r = n+2 by unfold n;omega] at u
  rw [show scale s (level s w)-2 = J s*level s w+D s+1+1+n by
    unfold scale n B M R;unfold R at r;omega]
  exact ⟨_,SingleMany.more (.push b (.refl _)) _ _,u⟩

theorem pick (h : s.m=1) (v : Route a0 w) :
    SingleOneLayer.Pick s (.D (.L w)) w (scale s (level s w)-1) 0 := by
  intro n x p y t
  have a : scale s (level s w)-1 = J s*level s w+D s+1+R s+s.r := by
    unfold scale B M R;omega
  rw [a] at t
  obtain ⟨_,d,g⟩ := SingleOneLayer.endB h (hold h v) x (pad (J s*level s w+D s+1+R s+s.r) p)
  exact (SingleLength.zero t).trans (g.trans (.ap (SingleTail.finish d) (.refl _)))

theorem projectB (h : s.m=1) (r : 2 ≤ R s) (v : Route a0 w) (x : T 1) :
    Conv (term s (.D (.L w)) x ⬝ pad (scale s (level s w)-2) k) (term s w x) := by
  obtain ⟨_,d,g⟩ := lastTwo h r v x (pad _ k)
  exact g.trans ((Conv.ap (.ap (SingleTail.finish d) (.refl _)) (.refl _)).trans (k_two _ _))

theorem projectA (h : s.m=1) (r : 2 ≤ R s) (x y : T 1) :
    Conv (U s ⬝ x ⬝ pad (M s+1-2) k ⬝ y) x := by
  have e := SingleRackStart.slot h x (pad (M s+1-2) k) y
  rw [show R s=R s-2+2 by omega,SingleList.final,SingleList.final] at e
  let l := x :: spell x y s.w :: copies x (R s-2)
  have f : l.length=M s+1-2 := by
    rw [show l.length=(R s-2)+1+1 by unfold l;rw [List.length_cons,List.length_cons,size]]
    unfold M R;unfold R at r;omega
  rw [List.append_assoc,List.singleton_append] at e
  exact e.trans ((skip k f [x,x]).trans (k_two _ _))

end FrontierResearch.SingleFinalPieces
