import FrontierResearch.SingleTimeTest

/-! A perfect tree loses at least one unit on the left of every self-application. -/
namespace FrontierResearch.SingleTimeSquare
open SingleTrace
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleTimeBase

open SingleShadowBase (same self)
open SingleShadowSquare (square node)
open SingleShadowFirst (earlier earlierFeed)
open SingleTimeWalk (loose tight)
open SingleTimeBound (skip pairs)
open SingleShape (letter Block dot nest feed_append)
open LastBlock (feed last basis)
variable {P Q R : List Block} {D : Int} {req flip : Bool}

theorem leaf (h : 0≤D) (p : D=0 → req=false) :
    loose thd hole f req D := by
  change loose thd (.leaf thd) f req D = true
  rw [loose,Bool.or_eq_true,Bool.or_eq_true]
  by_cases m : D=0
  · right;rw [p m,m];rfl
  exact .inl (.inr (decide_eq_true (by omega)))

theorem perfect (n : Nat) (f : List Row) (D : Int) (req : Bool)
    (h : 0≤D) (p : n=0 → D=0 → req=false) :
    loose thd (node n) f req D := by
  induction n generalizing f D req with
  | zero => exact leaf h (p rfl)
  | succ n ih =>
    change loose thd (.fork (node n) (node n)) f req D = true
    rw [loose,Bool.and_eq_true,skip,self,Bool.true_or,if_pos rfl]
    refine ⟨ih _ _ _ (by omega) (by intro _ _;exfalso;omega),ih _ _ _ h ?_⟩
    intro e _
    subst n
    rw [show node 0 = .leaf thd from rfl,self]
    simp

theorem double (n : Nat) : pairs (node (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairs (.fork (node (n+1)) (node (n+1))) = true
    rw [pairs,Bool.or_eq_true]
    exact .inr (Bool.and_eq_true_iff.mpr ⟨ih,ih⟩)

theorem enough (h : loose thd d f false i) : tight d f i := by
  cases d with
  | leaf => rfl
  | fork => rw [tight.eq_def];exact Bool.or_eq_true_iff.mpr (.inl h)

theorem outer (h : loose thd d [] false 1) (n : Nat) :
    tight (.fork d (node (n+1))) [] 0 := by
  rw [tight.eq_def]
  simp only [Bool.or_eq_true,Bool.and_eq_true]
  refine .inr ⟨enough h,?_⟩
  split
  · exact perfect _ _ _ _ (by decide) (fun _ _ => rfl)
  exact Bool.and_eq_true_iff.mpr ⟨double _,perfect _ _ _ _ (by decide) (by intro e;cases e)⟩

theorem earlierOK (off : earlier D d)
    (hv : v = SingleFollow.fst ∨ v = SingleFollow.snd)
    (j : Int) (h : D ≤ j+(if v=SingleFollow.fst then 2 else 1)) :
    loose v d f false j := by
  induction d generalizing D j f with
  | leaf i =>
    rw [loose,Bool.or_eq_true,Bool.or_eq_true]
    by_cases e : i=v
    · subst i
      have u : 0≤j := by
        rcases hv with rfl|rfl
        · change decide (2≤D) = true at off
          rw [decide_eq_true_eq] at off
          simp at h
          omega
        change decide (1≤D) = true at off
        rw [decide_eq_true_eq] at off
        change D≤j+1 at h
        omega
      rcases Int.lt_or_eq_of_le u with k|k
      · exact .inl (.inr (decide_eq_true k))
      exact .inr (Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true k⟩)
    exact .inl (.inl (by simp [e]))
  | fork x y ih jh =>
    rw [earlier,Bool.and_eq_true] at off
    rw [loose,Bool.and_eq_true,Bool.false_and]
    refine ⟨ih off.1 _ (by omega), jh off.2 _ ?_⟩
    split <;> omega

end FrontierResearch.SingleTimeSquare
