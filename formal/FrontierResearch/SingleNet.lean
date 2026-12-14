import FrontierResearch.SingleParity

/-! A trace with surplus operands. The input stack uses inert names.
There is no restriction at all on the residual stack. -/
namespace FrontierResearch.SingleNet
open T SingleTrace SingleWire SingleLength SingleProbe
open SingleHead (add)
open TriadRows (Row)
open LastBlock (basis)

def Probe (c : Row) (n m : Nat) :=
  ∃ p q, SingleStore.closed p ∧ Path c (add (p ⋄ F) n) q ∧ Neutral (some none) q m

def Beats (c : Row) (j r : Nat) := ∃ n m, Probe c n m ∧ r < j*(n-m)

def Action (p : T 1) (n m : Nat) :=
  ∀ {x z}, Added (p ⬝ x) n z → Added x m z

variable {x y z f a b : T 1} {c : Row}

theorem append (p : Raw) (i : Nat) : add p (i+1) = add p i ⋄ X := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih => exact ih _

theorem match_all (h : Matches c f p a) (v : Added a i z) :
    ∃ b, Matches c f (add p i) b ∧ Conv z b := by
  induction v with
  | same e => exact ⟨_,h,e⟩
  | push m v ih =>
    obtain ⟨_,q,t⟩ := ih
    rw [append]
    exact ⟨_,.ap q .x,v.trans (.ap t (.refl _))⟩

theorem residual (v : Neutral (some none) q m) (h : Matches c f q b) : Added f m b := by
  induction v generalizing b with
  | base => cases h; exact .same (.refl _)
  | arg _ ih =>
    cases h with
    | ap p _ => exact .push (ih p) (.refl _)

theorem action (v : Probe c n m) : ∃ p : T 1, Old c p ∧ Action p n m := by
  obtain ⟨p,q,t,g,l⟩ := v
  obtain ⟨a,d,h⟩ := make c t
  have o : Old c (sub (n := 1) Empty.elim a) :=
    ⟨_,Consume.from_closed d,RankOpen.closed _ 0⟩
  refine ⟨_,o,?_⟩
  intro x y z
  obtain ⟨_,s,e⟩ := match_all (.ap (h (f := x)) .f) z
  obtain ⟨_,r,w⟩ := moves g s
  exact before (residual l r) (e.trans w)

theorem bare (v : Represents (basis c) (SingleDepth.target n)) : Probe c n 0 := by
  obtain ⟨_,d,e⟩ := SingleProbe.forward v
  exact ⟨_,_,d,e,.base⟩

theorem required (h : Complete (basis c)) (j r : Nat) (pos : 1 ≤ j) : Beats c j r := by
  have g := Nat.mul_le_mul_right (r+1) pos
  rw [Nat.one_mul] at g
  exact ⟨r+1,0,bare (h _),g⟩

theorem lift (h : Action a n m) (i : Nat) : Action a (n+i) (m+i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro x z v
    cases v with
    | push g t => exact .push (ih g) t

theorem repeat_act (h : Action a (m+d) m) (i : Nat) (v : Added (SingleSeries.iter a x i) (m+i*d) z) :
    Added x m z := by
  induction i generalizing x with
  | zero => rw [Nat.zero_mul,Nat.add_zero] at v; exact v
  | succ i ih =>
    rw [SingleSeries.iter_succ,Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] at v
    exact ih (lift h (i*d) v)

end FrontierResearch.SingleNet
