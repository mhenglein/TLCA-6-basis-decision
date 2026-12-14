import FrontierResearch.SingleSoleStages

/-! Three interchangeable last-slot receivers give consecutive gains after bundling. The individual gains can be zero. -/
namespace FrontierResearch.SingleSoleGain
open T SingleWire SingleLength SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers eval)
open SingleOneTail (base)
open SingleTail (shift)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data P groups writes)
open SingleSoleFire (enough basic first)
open SingleBlankChoice (forward oldForward)
open SingleSoleLast (sel)
variable {F G : T (n+1) → T (n+1)}
open SingleSoleStages (Gain stage chain join)

def small (c : Data s) := c.t+(P s-(groups c.v+3))

def phase (c : Data s) (p x : T n) :=
  spell (forward s (sel s p c.v)) (spell (U s) x s.w) s.w

theorem result (c : Data s) (p x z : T n) :
    Added (p ⬝ base s c.a x) (P s-(groups c.v+1)) (phase c p x ⬝ z) := by
  have b := enough c
  have r : Added (eval s (base s c.a x) c.v ⬝ sel s p c.v) (P s) (phase c p x ⬝ z) := by
    rw [phase,writes c]
    exact first c _ _ _ _
  rw [show P s=groups c.v+1+(P s-(groups c.v+1)) by omega] at r
  obtain ⟨_,u,l⟩ := SingleOnePass.take r
  exact shift (SingleSoleLast.applySel c _ _ _ u) l

theorem gain (c : Data s) {p : T (n+1)} (o : Old (row s) p)
    (v : ∀ x y, Added x j (p ⬝ x ⬝ y)) : Gain s n (small c+j) := by
  refine ⟨phase c p,2,chain (stage c (old_u _))
    (stage c (oldForward (SingleSoleLast.old o _))),?_⟩
  intro x y i h hi
  cases i with
  | zero => contradiction
  | succ i =>
    obtain ⟨z,g⟩ := strip h
    have r := result c p x z
    have b := enough c
    rw [show P s-(groups c.v+1) = P s-(groups c.v+2)+1 by omega] at r
    obtain ⟨w,t⟩ := strip r
    rw [show i+1+(small c+j)=c.t+j+(P s-(groups c.v+2))+i by unfold small;omega]
    exact merge (merge (merge (c.adds x) (v _ w)) t) g

def amount (c : Data s) := (D s+2)*small c+2*D s+2

theorem adjacent (c : Data s) (n : Nat) :
    Gain s n (amount c) ∧ Gain s n (amount c+1) := by
  have a : Gain s n (small c+0) := gain c (old_k _) (fun _ _ => .same (k_two _ _))
  have b : Gain s n (small c+2) := gain c (old_ap (old_u _) (old_k _)) (basic c k)
  have g : Gain s n (small c+(P s+3)) := gain c
    (old_ap (old_ap (old_u _) (old_ap (old_u _) (old_k _))) (old_ap (old_u _) (old_k _)))
    (fun _ _ => .push (SingleSoleFire.seed c _) (.refl _))
  have x := join a (SingleSoleStages.copies b (D s+1))
  have y := join g (SingleSoleStages.copies a (D s+1))
  have e : J s=D s+(c.d+1) := weight c.balance
  constructor
  · rw [show amount c=small c+0+(D s+1)*(small c+2) by
      unfold amount;rw [Nat.mul_add (D s+1),Nat.succ_mul (D s+1)];omega]
    exact x
  apply SingleSoleStages.less c
  rw [show c.d+1+(amount c+1) = small c+(P s+3)+(D s+1)*(small c+0) by
    unfold amount P;rw [Nat.add_zero (small c),Nat.succ_mul (D s+1)];omega]
  exact y

end FrontierResearch.SingleSoleGain
