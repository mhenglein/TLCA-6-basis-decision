import FrontierResearch.SingleDifference

/-! Open exchange and every closed projection can hold together without open composition. Closed exchange cannot be inferred by abstracting an arbitrary old name. -/
namespace FrontierResearch.SingleSeparation
open T SingleWire SingleLength
open SingleSeries (pad iter)

open SingleDifference
open SingleOpen (Exchange Composition)
open LastBlock (basis)

theorem load {a : T n} (v : Wraps a m) (x : T n) (r : Nat) :
    Conv (middle r a (pad ((r+2)*(r+2)) x)) (pad ((r+3)*(m+r+1)) x) := by
  have t := nested v (pad ((r+2)*(r+2)) x) (r+3)
  rw [← pad_add,show (r+3)*m+(r+2)*(r+2) = (r+3)*(m+r+1)+1 by
    rw [Nat.mul_succ (r+3),Nat.mul_add (r+3),Nat.mul_succ (r+2),
      Nat.mul_succ (r+2),Nat.succ_mul (r+2) r];omega] at t
  exact (Conv.ap t (.refl a)).trans (k_two _ _)

theorem last (m r : Nat) (x f : T n) :
    Conv (middle r (u (rule m r) ⬝ f) (pad ((r+3)*(m+r+1)) x)) (x ⬝ f) := by
  obtain ⟨_,g,e⟩ := stock m r (r+2) f (pad ((r+3)*(m+r+1)) x) (u (rule m r) ⬝ f)
  exact e.trans (.ap (zero (cancel _ 0 g)) (.refl _))

def flip (m r : Nat) (a b f : T n) :=
  route m r (call m r a (call m r (u (rule m r) ⬝ f) b)) (r+2)

theorem act {a b : T n} (v : Wraps a m) (w : Wraps b ((r+1)*(r+4))) (x f : T n) :
    Conv (flip m r a b f ⬝ x) (x ⬝ f) := by
  let y := pad ((r+2)*(r+2)) x
  let t := u (rule m r) ⬝ f
  let l := call m r t b
  let Y := pad ((r+3)*(m+r+1)) x
  have i := merge (give m r a l y) (feed m r (call m r a l) x (r+2))
  have e := before (give m r t b Y) (Conv.ap (.refl l) (load v x r))
  have j := merge (Added.same (w (middle r t Y))) (merge e i)
  rw [show 0 + (r+1+(r+1+(r+1)*(r+2))) = (r+1)*(r+4)+0 by
    rw [Nat.mul_succ (r+1) (r+3),Nat.mul_succ (r+1) (r+2)]; omega] at j
  exact (zero (cancel _ 0 j)).trans (last m r x f)

theorem exchange (m r : Nat) : Exchange (rule (m+2) r) := by
  let c := rule (m+2) r
  obtain ⟨a,ha,v⟩ := SingleDepth.supply (all (m+2) r (m+2)) 2
  obtain ⟨b,hb,w⟩ := SingleDepth.supply (all (m+2) r ((r+1)*(r+4))) 2
  have hf : Old c Cancel.f := ⟨_,Consume.Tree.name (d := 2) none,rfl⟩
  have h : Old c (flip (m+2) r a b Cancel.f) :=
    old (allowed ha (allowed (old_ap (old_u _) hf) hb)) (r+2)
  obtain ⟨l,g,p⟩ := h
  refine ⟨_,g,?_⟩
  rw [p]
  exact act v w _ _

theorem separate (m r : Nat) :
    let c := rule (m+2) r
    (∀ d, Represents (basis c) (SingleDepth.target d)) ∧ Exchange c ∧
    ¬ Composition c ∧ ¬ Represents (basis c) SingleReturn.turn ∧ ¬ Complete (basis c) := by
  let c := rule (m+2) r
  have g := exchange m r
  have h := blocked m r
  refine ⟨all _ _,g,fun v => h ((SingleUniform.two_tests c).mpr ⟨g,v⟩),?_,h⟩
  exact SingleEnding.denied SingleShape.dot SingleShape.dot
    (List.replicate m SingleShape.dot) _ _

end FrontierResearch.SingleSeparation
