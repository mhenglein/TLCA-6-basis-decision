import FrontierResearch.SingleBeaconStage
import FrontierResearch.SingleBeaconGate

/-! An irregular second leading block. The two branches at a square
may be chosen independently. Each additional right subtree is erased. -/
namespace FrontierResearch.SingleBeaconStageTree
open SingleTrace
open SingleOrbitBase (eval plug strip)
open SingleShadowSquare (square)
open SingleShape (Block)
open SingleBeaconBase (Table rule E)
open SingleBeaconGate (Start Fits check)
open LastBlock (basis)

variable {r w : Block} {q v : Raw} {b n t : Nat}

/-- A is either the initial perfect tree or (A A) Z for arbitrary Z. -/
inductive Branch (b : Nat) : Block → Prop
  | base : Branch b (square b)
  | grow {x y : Block} (a : Branch b x) (d : Branch b y) (z : Block) :
      Branch b (.fork (.fork x y) z)

/-- The second leading block is A A. -/
inductive Root (b : Nat) : Block → Prop
  | pair {x y : Block} (a : Branch b x) (d : Branch b y) : Root b (.fork x y)

theorem squareStart (n : Nat) : Start (square (n+1)) (n+1) := by
  induction n with
  | zero => exact .base
  | succ n ih => exact .next ih _

theorem depth (a : Branch (n+1) w) : ∃ i, Start w (n+1+2*i) := by
  induction a with
  | base => exact ⟨0,squareStart n⟩
  | @grow x y _ _ z l _ =>
    obtain ⟨i,f⟩ := l
    refine ⟨i+1,?_⟩
    rw [show n+1+2*(i+1) = n+1+2*i+1+1 by omega]
    exact .next (.next f y) z

theorem start (a : Root (t+3) r) : ∃ n, Start r (t+3+1+2*n) := by
  cases a with
  | @pair x y l _ =>
    obtain ⟨i,f⟩ := depth (n:=t+2) l
    refine ⟨i,?_⟩
    rw [show t+3+1+2*i = t+3+2*i+1 by omega]
    exact .next f y

theorem branchValue (a : Branch b w) (s : E r (eval (square b) q) v)
    (h : E r (v ⋄ v) (.k ⋄ v)) : E r (eval w q) v := by
  induction a with
  | base => exact s
  | grow _ _ z l g => exact strip ((plug l g).trans h) (eval z q)

theorem rootValue (a : Root b w) (s : E r (eval (square b) q) v)
    (h : E r (v ⋄ v) (.k ⋄ v)) : E r (eval w q) (.k ⋄ v) := by
  cases a with
  | pair l g => exact (plug (branchValue l s h) (branchValue g s h)).trans h

theorem ofTable {L Lr : Raw} (a : Root (t+3) r) (d : t=3 ∨ t=4)
    (c : Table r t L Lr) : Complete (basis (rule r)) :=
  SingleBeaconStage.fromChain c d (fun _ _ s h => rootValue a s h)

theorem complete (a : Root (t+3) r) (d : t=3 ∨ t=4)
    (tables : ∀ h, Fits r h → ∃ L Lr, Table r t L Lr) :
    Complete (basis (rule r)) := by
  obtain ⟨n,f⟩ := start a
  obtain ⟨_,_,c⟩ := tables _ (check f (by omega))
  exact ofTable a d c

end FrontierResearch.SingleBeaconStageTree
