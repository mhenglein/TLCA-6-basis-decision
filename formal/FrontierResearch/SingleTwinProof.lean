import FrontierResearch.SingleTwinPair

/-! Exclude leading blocks starting with a square when the path allowance holds. -/
namespace FrontierResearch.SingleTwinProof
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (last basis feed)
open SingleShape (Block dot)
open SingleShadowSquare (square node)
open SingleShadowRho (rho)
open SingleYield (ap lift)
open SingleTwinSim
variable {c d : Row} {a b t z p q x y W f p' q' a' b' t' z' : Raw}
variable {e r s l : List Raw} {i j k n m h N : Nat}
variable {P Q : List Block} {w : Block}

open SingleTwinForm SingleTwinEnd SingleTwinJoin SingleTwinLoop SingleTwinPair

theorem next (h : First P) (ok : Fits P) (ih : Upper P N) (j : Join P N) (k : n≤N)
    (u : Pass (rule P) p t e r n) (v : On (rule P) t r m) : Bound P p t e r n := by
  cases u with
  | step s u => exact SingleTwinSide.stepCase ih s u v (by omega)
  | k => exact SingleTwinSide.kCase _
  | u f => exact SingleTwinSide.earlier ih (by omega) f v
  | one f =>
    have z := SingleTwinSide.secondLoss f
    simp only [Bound,List.length_cons]
    exact ⟨by omega,fun g => by exfalso;omega⟩
  | two f =>
    unfold rule at f
    cases f with
    | right p y =>
      cases y
      rw [run,fix] at p
      exact outer ih (by omega) p v
    | left z =>
      cases z with
      | left w =>
        have g := lose h ih (by omega) ok w v
        exact ⟨by omega,fun m => by exfalso;omega⟩
      | right p y =>
        cases y with
        | left s => cases s
        | right w s =>
          cases s
          rw [fix] at p
          exact inner ih j (by omega) p w v

theorem both (h : First P) (ok : Fits P) (N : Nat) : Upper P N ∧ Join P N := by
  induction N with
  | zero =>
    unfold Upper Join
    constructor <;> intros <;> exfalso <;> omega
  | succ N ih =>
    obtain ⟨a,b⟩ := ih
    exact ⟨fun k => next h ok a b (Nat.le_of_lt_succ k),
      fun k => join a b (Nat.le_of_lt_succ k)⟩

theorem exclude (h : First P) (ok : Fits P) : ¬ Complete (basis (rule P)) := by
  intro yes
  obtain ⟨p,n,_,u⟩ := obstruction yes
  exact Nat.not_succ_le_self _ ((both h ok (n+1)).1 (Nat.lt_succ_self _) u (.hit rfl)).1

theorem start (i : Nat) : Begins (square (i+1)) := by
  rw [square]
  intro h
  cases h

theorem fits (P : List Block) (h : ∀ w ∈ P, ∃ n, w=square n) : Fits P := by
  induction P with
  | nil => trivial
  | cons w P ih =>
    obtain ⟨n,rfl⟩ := h w (.head _)
    exact ⟨Nat.le_trans (SingleShadowRho.one _) (Nat.succ_le_succ (Nat.zero_le _)),
      ih (fun w v => h _ (.tail _ v))⟩

theorem perfect (i : Nat) (h : ∀ w ∈ P, ∃ n, w=square n) :
    ¬ Complete (basis (rule (square (i+1)::P))) :=
  exclude ⟨_,_,rfl,start i⟩ ⟨Nat.le_trans (SingleShadowRho.one _) (Nat.succ_le_succ (Nat.zero_le _)),fits P h⟩

def begins : Block → Bool
  | .leaf _ => false
  | .fork _ _ => true

theorem sound (u : begins w) : Begins w := by
  intro h
  subst w
  contradiction

def listCheck : List Block → Bool
  | [] => true
  | w::P => decide (rho w ≤ P.length+1) && listCheck P

theorem good (v : listCheck P) : Fits P := by
  induction P with
  | nil => trivial
  | cons w P h =>
    rw [listCheck,Bool.and_eq_true] at v
    exact ⟨of_decide_eq_true v.1,h v.2⟩

def test : List Block → Bool
  | [] => false
  | w::P => begins w && listCheck (w::P)

theorem negative (v : test P) : ¬ Complete (basis (rule P)) := by
  cases P with
  | nil => contradiction
  | cons w P =>
    rw [test,Bool.and_eq_true] at v
    exact exclude ⟨_,_,rfl,sound v.1⟩ (good v.2)

end FrontierResearch.SingleTwinProof
