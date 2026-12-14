import FrontierResearch.SingleSoleGain

/-! Correct any desired cut using only stages. The cost is fixed before choosing a payload to follow the cut. -/
namespace FrontierResearch.SingleSoleCorrect
open T SingleWire SingleLength SingleSpelling
open SingleWord (Word)
open SingleBlankBase (Layers eval)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data writes)
open SingleSoleFire (one)
variable {F G : T (n+1) → T (n+1)}
open SingleSoleStages (Can Gain stage chain change join)
open SingleSoleGain (adjacent amount)
open SingleSoleStages (padding)

def Undo (F : T (n+1) → T (n+1)) (i : Nat) :=
  ∀ {x y}, Added (F x) i y → Conv y x

theorem many (c : Data s) (n m i : Nat) (h : i ≤ m) :
    Gain s n (m*amount c+i) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.zero_mul,show i=0 by omega]
    exact SingleSoleStages.none s _
  | succ m ih =>
    obtain ⟨j,k,t,u,rfl⟩ := SingleWordPhase.sum m i h
    have e : Gain s n (amount c+k) := by
      match k with
      | 0 => exact (adjacent c n).1
      | 1 => exact (adjacent c n).2
      | _+2 => exfalso;omega
    rw [Nat.succ_mul,show m*amount c+amount c+(j+k)=m*amount c+j+(amount c+k) by omega]
    exact join (ih j t) e

theorem correct (c : Data s) (n i : Nat) :
    ∃ F : T (n+1) → T (n+1), ∃ l, Can s F l ∧ Undo F i := by
  cases i with
  | zero => exact ⟨id,_,SingleSoleStages.empty s,fun u => zero u⟩
  | succ i =>
    obtain ⟨j,m,h,e⟩ := SingleWordPhase.congruence (c.d+1) (i+1+c.d*amount c) (Nat.succ_pos _)
    obtain ⟨_,_,u,g⟩ := many c n c.d j (Nat.le_of_lt_succ h)
    refine ⟨_,_,chain (padding c m) u,fun v => ?_⟩
    have k := g v (Nat.succ_pos _)
    rw [← Nat.add_assoc,e] at k
    exact SingleTail.finish k

theorem evalConv (s : Spec) (v : Layers) (h : Conv x y) :
    Conv (eval s x v) (eval s y v) := by
  induction v with
  | seed => exact .ap (.refl _) h
  | one _ ih => exact .ap (.refl _) ih
  | both _ ih => exact .ap (.ap (.refl _) ih) (.refl _)

theorem clean (c : Data s) (n : Nat) :
    ∃ l, Can (n := n) s (fun x => eval s x c.v) l := by
  obtain ⟨F,l,u,g⟩ := correct c n c.t
  refine ⟨_,change (chain u (stage c (old_u _))) (fun x => ?_)⟩
  rw [writes c]
  exact evalConv s c.v (g (c.adds (F x)))

end FrontierResearch.SingleSoleCorrect
