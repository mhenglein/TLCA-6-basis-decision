import FrontierResearch.SingleZeroStart

/-! With two trailing copies the initial B gives its predecessor the transformed word and two copies of Q. In one case both survive, in the other the first one triggers a partial U. -/
namespace FrontierResearch.SingleZeroTwo
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleOneLoad (C)
open SingleBlankBase (Layers Scope B)
open SingleLength (Added merge)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (Acts cost)
variable {v : Layers}
open SingleZeroFrame (Frame)
variable {b : Frame s}
open SingleZeroList (start)
open SingleZeroResponse (Sends)
open SingleBlankTrigger (single)
open SingleBlankLayer (underTwo)
open SingleZeroStart (startAt again once)
open SingleLength (Increases)

theorem prepare (c : Scope s) (r : R s=2) (g : Conv (spell a y s.w) f) :
    Conv (B s a ⬝ y) (a ⬝ spell f a s.w ⬝ f ⬝ f) :=
  (underTwo c r _ _).trans (.ap (.ap (.ap (.refl _)
    (SingleBlankDelay.change g _ _)) g) g)

theorem two (p : Sends b x f) (r : R s=2) (v : Increases a b.n) (n : 2<b.n)
    (q : Conv (spell a y s.w) f) : Conv (B s a ⬝ y) f := by
  have u : Acts a b.n := fun y z => .push (v y) (.refl _)
  have m := startAt p u (by omega)
  obtain ⟨t,h,g⟩ := unpack (v (spell f a s.w))
  exact (prepare b.d.toScope r q).trans
    ((Conv.ap (.ap g (.refl _)) (.refl _)).trans (again m n h _))

theorem one (p : Sends b x f) (r : R s=2) (v : Acts a b.n) (n : b.n=2)
    (q : Conv (spell a y s.w) f) : Conv (B s a ⬝ y ⬝ k) f := by
  have m := startAt p v (by omega)
  obtain ⟨t,h,g⟩ := unpack (v (spell f a s.w) f)
  have w := (prepare b.d.toScope r q).trans ((Conv.ap g (.refl _)).trans (once m n h _))
  exact (Conv.ap w (.refl k)).trans (k_two _ _)

theorem incWord (v : Increases a n) (w : Word) (x : T 1) :
    Added x (cost w n) (spell a x w) := by
  induction w with
  | start => rw [cost,lefts,rights,Nat.one_mul,Nat.add_zero];exact v _
  | L w ih =>
    rw [cost,lefts,rights,Nat.succ_mul,Nat.add_right_comm]
    exact merge ih (v _)
  | D w ih => exact .push ih (.refl _)

theorem full (v : Increases a n) (w : Word) (p : T 1) :
    Conv (spell a (pad (cost w n) p) (.D w)) (p ⬝ a) :=
  .ap (SingleTail.finish (incWord v _ _)) (.refl _)

theorem single (c : Scope s) (h : s.w=.D (.L w)) (a p : T 1) :
    Conv (spell (U s ⬝ a) (pad (C s-1) p) s.w) (p ⬝ a) := by
  obtain ⟨_,m,u⟩ := SingleBlankTrigger.tailD c h a (pad (C s-1) p)
  exact u.trans (.ap (SingleTail.finish m) (.refl _))

end FrontierResearch.SingleZeroTwo
