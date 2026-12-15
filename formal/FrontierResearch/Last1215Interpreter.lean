import FrontierResearch.Last1215Moves
import FrontierResearch.Last1215Project

/-! Reflection uses a strictly smaller head cost for every instruction.
It works for arbitrary computations. The number of pending pairs of K
arguments is carried in the induction hypothesis without a bound. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open T Parallel Head
open HaltCost (Strict)
open SingleArbitrary1215 (toSteps rawPath dropK feed fill tw reduceTag selectFirst selectLast)
open Cancel (steps_conv)

variable {n h : Nat} {m : CL} {g a b d p q s t x y z : T n}

open SingleTrace (Raw X F)
variable {l : List Raw} {f : Raw} {w j i : Nat}

theorem eraseEven (i : Nat) : Steps (trail T.ap k (2*i) (k : T n)) k := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [Nat.mul_succ]
    exact ((ih.app (.refl k)).app (.refl k)).trans (dropK _ _)

theorem keepEven (i : Nat) : Steps (trail T.ap k (2*i) ((k : T n) ⬝ k)) (k ⬝ k) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [Nat.mul_succ]
    exact ((ih.app (.refl k)).app (.refl k)).trans ((dropK k k).app (.refl k))

theorem acceptStep (u : Acts m (2*w) g) (s : Steps (answer g f l) y) (t : Steps y k) :
    Steps (job g f l) k := by
  have v := toSteps (advance u (s.trans t))
  rw [show 2*w+32=2*(w+16) by omega] at v
  exact v.trans (eraseEven _)

theorem forward (u : Acts m (2*w) g) (p : Wins f l) : Steps (job g f l) k := by
  induction p with
  | ok => exact acceptStep u (accepted u) (.refl _)
  | push _ t => exact acceptStep u (pickAp u _ _ _) t
  | take _ t => exact acceptStep u (takeK u _ _ _) t
  | split _ t => exact acceptStep u (takeS u _ _ _ _) t

theorem trailAdd (a b : Nat) (z : T n) :
    trail T.ap k a (trail T.ap k b z) = trail T.ap k (b+a) z := by
  induction a with
  | zero => rfl
  | succ a ih => rw [trail,ih,← Nat.add_assoc];rfl

theorem strictTrail (p : Strict a b) (j : Nat) :
    Strict (trail T.ap k j a) (trail T.ap k j b) := by
  induction j with
  | zero => exact p
  | succ j ih => exact HaltCost.left ih k

abbrev name : T 2 := var none
def Watch (x : T 2) (j i : Nat) := Timed (trail T.ap k (2*j) x ⬝ name ⬝ k) name i

theorem cheaper {g y : T 2} (u : Acts m (2*w) g)
    (v : Steps (answer g f l) y) (s : Watch (job g f l) j i) :
    ∃ i', Watch y (w+16+j) i' ∧ i' < i := by
  have t := strictTrail (advance u v) (2*j)
  rw [trailAdd,show 2*w+32+2*j = 2*(w+16+j) by omega] at t
  exact HaltCost.decrease s (HaltCost.left (HaltCost.left t name) k)

theorem noBad (s : Watch (k ⬝ k) j i) : False := by
  have v := ((keepEven (n:=2) j).app (.refl name)).app (.refl k)
  have y := v.trans ((dropK k name).app (.refl k))
  have t := (steps_conv y).symm.trans (steps_conv s.path.steps)
  have u := expose_name ((k_one k).symm.trans t)
  cases u with | more p => cases p

theorem backwards {g : T 2} (u : Acts m (2*w) g)
    (s : Watch (job g f l) j i) : Wins f l := by
  induction i using Nat.strongRecOn generalizing j f l with
  | ind i rec =>
    have bad (v : Steps (answer g f l) (k ⬝ k)) : False := by
      obtain ⟨_,y,_⟩ := cheaper u v s
      exact noBad y
    cases f with
    | name a =>
      match a,l with
      | none,[] => exact .ok
      | none,p::l => exact (bad (extra u p l)).elim
      | some none,l => exact (bad (rejected u l)).elim
    | ap a b =>
      obtain ⟨_,t,v⟩ := cheaper u (pickAp u a b l) s
      exact .push (rec _ v t)
    | k =>
      match l with
      | [] => exact (bad (shortK u _ (by decide))).elim
      | [a] => exact (bad (shortK u _ (by simp))).elim
      | a::b::s' =>
        obtain ⟨_,t,v⟩ := cheaper u (takeK u a b s') s
        exact .take (rec _ v t)
    | u =>
      match l with
      | [] => exact (bad (shortS u _ (by decide))).elim
      | [a] => exact (bad (shortS u _ (by simp))).elim
      | [a,b] => exact (bad (shortS u _ (by simp))).elim
      | a::b::x::s' =>
        obtain ⟨_,t,v⟩ := cheaper u (takeS u a b x s') s
        exact .split (rec _ v t)

theorem exactTest (le : Enough m (2*w)) :
    Complete (input m (2*w)) ↔ Accepts m := by
  have u := acts m (2*w) 2
  constructor
  · intro ok
    have e := necessary le ok
    have t := ((Conv.ap (Conv.ap e (.refl name)) (.refl k)).trans (k_two name k))
    obtain ⟨i,p⟩ := Timed.measure (expose_name t)
    refine backwards (j := 0) (i := i) u ?_
    rw [startJob]
    exact p
  intro good
  apply sufficient
  unfold Success
  rw [← startJob]
  exact forward u good

end FrontierResearch.Last1215
