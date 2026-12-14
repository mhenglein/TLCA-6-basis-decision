import FrontierResearch.SingleShadowFirst

/-! Perfect trees of arbitrary height satisfy every positive tight query. -/
namespace FrontierResearch.SingleShadowSquare
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleShadowBase

open SingleShadowAsk SingleShadowTest
open SingleShape (Block dot letter nest feed_append)
open LastBlock (last feed basis)
variable {P Q R : List Block} {D : Int} {req flip : Bool}

open SingleShadowFirst (leftLoose)

def square : Nat → Block
  | 0 => dot
  | h+1 => .fork (square h) (square h)

abbrev node (n : Nat) := last (square n)

theorem held (q : Row) (f : List Row) : (q::f).any (same q) = true := by
  simp [self]

theorem loose (n : Nat) (f : List Row) (D : Int) (req : Bool)
    (pos : 0≤D) (h : D=0 → if n=0 then req=false else f.any (same (node n)) = true) :
    ask thd (node n) f (.loose req D) := by
  induction n generalizing f D req with
  | zero =>
    change ask thd (.leaf thd) f _ = true
    simp [ask,leaf]
    by_cases hd : D=0
    · simp [hd,show req=false from h hd]
    exact .inl (by omega)
  | succ n ih =>
    change ask thd (.fork (node n) (node n)) f _ = true
    rw [ask,Bool.and_eq_true]
    refine ⟨leftLoose (ih _ _ _ (by omega) (by intro _;exfalso;omega)),?_⟩
    rw [onRight]
    apply ih
    · split
      · exact pos
      rename_i a
      have nz : D≠0 := fun u => a (h u)
      omega
    intro _
    split
    · rename_i e
      subst n
      have q : node 0 = .leaf thd := rfl
      rw [q,held]
      simp
    exact held _ _

theorem below (n : Nat) (f : List Row) (D : Int) (req : Bool)
    (pos : 0≤D) (h : n=0 → req=false) :
    ask thd (node n) (node n::f) (.loose req D) := by
  apply loose _ _ _ _ pos
  intro _
  split
  · exact h ‹_›
  exact held _ _

theorem tight (n : Nat) (f : List Row) (j : Nat) :
    ask thd (node n) f (.tight j) := by
  induction n generalizing f j with
  | zero => rfl
  | succ n ih =>
    change ask thd (.fork (node n) (node n)) f _ = true
    rw [ask,Bool.and_eq_true]
    refine ⟨ih _ (j+1),?_⟩
    simp only [onRight.eq_def]
    split
    · exact below _ _ _ _ (by omega) (fun _ => rfl)
    cases j with
    | succ j => exact ih _ _
    | zero =>
      simp only [Bool.or_eq_true]
      right
      apply below _ _ _ _ (by omega)
      intro h
      subst n
      rw [show node 0 = .leaf thd from rfl,held]
      rfl

theorem height (n : Nat) : SingleInnerPath.delta (square n)=n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [square,SingleInnerPath.delta,ih];omega

end FrontierResearch.SingleShadowSquare
