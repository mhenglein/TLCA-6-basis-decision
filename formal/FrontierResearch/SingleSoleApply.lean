import FrontierResearch.SingleSolePut

/-! Compile applications of arbitrary older terms and absorb the controls using closed projections. -/
namespace FrontierResearch.SingleSoleApply
open T SingleWire SingleLength SingleSpelling
open SingleWord (Word)
open SingleBlankBase (Layers)
open SingleTail (shift)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data groups)
variable {F G : T (n+1) → T (n+1)}
open SingleSoleStages (Can chain change)
open SingleSoleCorrect (clean)
open SingleSolePut (Put put)
open SingleMany (operands)
open SingleSeries (list)
open LastBlock (basis)

def Apply (s : Spec) (n l : Nat) :=
  ∀ {a : T (n+1)}, Old (row s) a → Can s (fun x => a ⬝ x) l

theorem many (h : Put s n l) (i : Nat) :
    Can (n := n) s (fun x => list x k i) (i*l) := by
  induction i with
  | zero => rw [Nat.zero_mul];exact SingleSoleStages.empty s
  | succ i ih =>
    rw [Nat.succ_mul]
    exact chain ih (h (old_k _))

theorem use (c : Data s) (n : Nat) : ∃ l, Apply s n l := by
  obtain ⟨m,t⟩ := clean c n
  obtain ⟨l,u⟩ := put c n
  refine ⟨m+l+(groups c.v+1)*l,fun {a} o => ?_⟩
  apply change (chain (chain t (u (SingleSoleLast.old o c.v))) (many u _))
  intro x
  exact SingleSoleLast.applySel c c.v a x (operands _ _ _)

theorem run (q : ∀ i, Represents (basis (row s)) (SingleDepth.target i))
    (b : Can s F l) : ∃ p, Old (row s) p ∧ ∀ x, Conv (p ⬝ x) (F x) := by
  obtain ⟨a,o,h⟩ := SingleDepth.supply (q l) n
  obtain ⟨p,v,f⟩ := b o
  exact ⟨p,v,fun x => SingleTail.finish (shift (h _) (f x))⟩

theorem sufficient (c : Data s)
    (q : ∀ i, Represents (basis (row s)) (SingleDepth.target i)) :
    Complete (basis (row s)) := by
  have f : Old (row s) Cancel.f := ⟨_,Consume.Tree.name (d := 2) none,rfl⟩
  have g : Old (row s) Cancel.g := ⟨_,Consume.Tree.name (d := 2) (some none),rfl⟩
  obtain ⟨_,h⟩ := put c 2
  obtain ⟨_,a⟩ := use c 2
  apply (SingleUniform.two_tests _).mpr
  constructor
  · obtain ⟨_,⟨_,t,rfl⟩,e⟩ := run q (h f)
    exact ⟨_,t,e _⟩
  obtain ⟨_,⟨_,t,rfl⟩,e⟩ := run q (chain (a g) (a f))
  exact ⟨_,t,e _⟩

end FrontierResearch.SingleSoleApply
