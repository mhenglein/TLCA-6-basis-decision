import FrontierResearch.SingleBinary

/-! Select a leaf at the desired depth parity through a marker whose
initial capacity is bounded only by the given input tree. -/
namespace FrontierResearch.SingleLeaf
open T SingleWire SingleRear SingleTriple SingleBinary
open SingleShape (Block)
open SingleRetract (eval degrees)
open LastBlock (last)
open SinglePath (aligned)

def chosen : Bool → Block → Bool
  | i, .leaf _ => !i
  | i, .fork p q => chosen (!i) p || chosen (!i) q

theorem absence (p : Block) (i : Bool) :
    aligned i (last p) = !chosen i p := by
  induction p generalizing i with
  | leaf v => match v with
    | none => simp [last,aligned,chosen]
  | fork a b x y => simp [last,aligned,chosen,x,y]

def size : Block → Nat
  | .leaf _ => 1
  | .fork p q => size p + size q

theorem bigger (p : Block) : degrees p < size p := by
  induction p with
  | leaf => exact Nat.zero_lt_one
  | fork a b x y => rw [degrees,size]; omega

variable {r : Block} (s : Kit r) (N : Nat)

def value (p : Block) (z : T 1) := eval (M s N ⬝ z) p

def payload : Block → T 1 → T 1
  | .leaf _, z => z
  | .fork p q, z => data s (payload p z) (value s N q z)

theorem push_all (p : Block) (h : size p ≤ N) (z : T 1) :
    Conv (value s N p z) (M s (N-degrees p) ⬝ payload s N p z) := by
  induction p with
  | leaf => exact .refl _
  | fork p q x y =>
    rw [degrees,payload]
    rw [size] at h
    have d := bigger p
    have e := bigger q
    have g := x (by omega)
    rw [show N-degrees p = (N-(degrees p+1))+1 by omega] at g
    exact (push g (value s N q z)).trans (mark s _ _ _)

theorem unpack (p : Block) (h : size p ≤ N) :
    Reads r true (value s N p) (payload s N p) :=
  seq (same (push_all s N p h)) (peel s _ _)

theorem select (p : Block) (h : size p ≤ N) (a : chosen i p) :
    Reads r i (payload s N p) (fun z => z) := by
  induction p generalizing i with
  | leaf =>
    cases i
    · exact same (fun z => .refl z)
    contradiction
  | fork p q x y =>
    rw [size] at h
    simp only [chosen,Bool.or_eq_true] at a
    have e : (true ^^ !i) = i := by cases i <;> rfl
    rcases a with l | w
    · have t := seq (left s (g := value s N q)) (x (by omega) l)
      rw [e] at t
      exact t
    have t := seq (seq (right s (f := payload s N p)) (unpack s N q (by omega))) (y (by omega) w)
    rw [show (false ^^ true) = true from rfl,e] at t
    exact t

theorem start : Supply r false (value s N r) := by
  refine ⟨_,oldG s (oldL s (old_k _)) (base_old _) (oldM s N),fun z => ?_⟩
  exact (triple s _ _ _ _).trans ((turn s _ _).trans
    ((push (load _ _) _).trans (k_two _ _)))

theorem identity (s : Kit r) (a : chosen true r) : Depth r 0 := by
  have d := seq (unpack s (size r) r (Nat.le_refl _)) (select s (size r) r (Nat.le_refl _) a)
  obtain ⟨_,t,v⟩ := d false (start s _)
  exact ⟨_,t,v⟩

end FrontierResearch.SingleLeaf
