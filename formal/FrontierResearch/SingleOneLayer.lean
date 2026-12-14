import FrontierResearch.SingleOneLoad

/-! A layer consisting of L or LD exposes its stored value on a selector. A single L needs one further argument. LD needs none. -/
namespace FrontierResearch.SingleOneLayer
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleOneTail (Route term)
open SingleOneLoad (C)
open SingleSeries (list)
open SingleMany (operands more)
variable {w : Word}

def Holds (s : Spec) (w : Word) (i : Nat) :=
  ∀ {n} (x y z : T n), Added y i (spell (term s w x) y s.w ⬝ z)

theorem inc {a : T n} (u : Increases a i) (x : T n) (d : Word) :
    Added x (lefts d*i+rights d) (spell a x d) := by
  induction d with
  | start => rw [lefts,rights,Nat.one_mul];exact u _
  | L d ih =>
    rw [lefts,rights,Nat.succ_mul,Nat.add_right_comm]
    exact merge ih (u _)
  | D d ih => exact .push ih (.refl _)

theorem call (h : s.m = 1) (v y : T n) :
    Conv (U s ⬝ v ⬝ U s ⬝ y)
      (list (spell v y s.w ⬝ v ⬝ spell v v s.w) v (R s+s.r)) := by
  have t := act s v (U s) y
  have g := act s v (spell v y s.w) v
  rw [h,R,SingleMany.first] at t
  rw [h] at g
  refine t.trans ((SingleMany.carry g v s.r).trans ?_)
  have add (p : T n) (a b : Nat) : list (list p v a) v b = list p v (a+b) := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg (fun z => z ⬝ v) ih
  rw [add]
  exact .refl _

theorem endB (h : s.m = 1) (u : Holds s w i) (x y : T n) :
    ∃ z, Added y (i+R s+s.r) z ∧
      Conv (term s (.D (.L w)) x ⬝ y) (z ⬝ term s w x) := by
  let v := term s w x
  have f := call h v y
  have b : R s+s.r = (s.r+s.r)+1 := by unfold R;omega
  rw [b] at f
  rw [show i+R s+s.r = i+1+(s.r+s.r) by unfold R;omega]
  exact ⟨_,more (.push (u x y v) (.refl _)) _ _,f⟩

theorem holds (h : s.m = 1) (e : Route a w) : ∃ i, Holds s w i := by
  induction e with
  | start | resume | single =>
    exact ⟨C s+1,fun x y z => SingleOneLoad.full h s.w _ y z⟩
  | @both _ v _ ih =>
    obtain ⟨i,u⟩ := ih
    let j := i+R s+s.r+1
    have r {n : Nat} (x : T n) : Increases (term s (.D (.L v)) x) j := by
      intro y
      obtain ⟨_,t,k⟩ := endB h u x y
      exact .push t k
    exact ⟨J s*j+D s+1,fun x y z => .push (inc (r x) y s.w) (.refl _)⟩

def Pick (s : Spec) (w v : Word) (b l : Nat) :=
  ∀ {n} (x p y : T n), Added (term s w x ⬝ pad b p) l y → Conv y (p ⬝ term s v x)

theorem single (s : Spec) (w : Word) : Pick s (.L w) w (M s) 1 := by
  intro _ x p y t
  cases t with
  | push j r => exact r.trans ((Conv.ap (zero j) (.refl _)).trans (select s _ _ _))

theorem both (h : s.m = 1) (e : Route a w) : ∃ b, Pick s (.D (.L w)) w b 0 := by
  obtain ⟨i,u⟩ := holds h e
  refine ⟨i+R s+s.r,?_⟩
  intro n x p y t
  obtain ⟨_,d,g⟩ := endB h u x (pad (i+R s+s.r) p)
  exact (zero t).trans (g.trans (.ap (SingleTail.finish d) (.refl _)))

end FrontierResearch.SingleOneLayer
