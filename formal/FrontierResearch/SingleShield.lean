import FrontierResearch.SingleBuried

/-! Extend the closed exchange obstruction to a trailing operand in
which every occurrence of the other earlier binder b is inside a
subtree b P. No other occurrences of b are allowed. -/
namespace FrontierResearch.SingleShield
open SingleTrace SingleHead SingleStore
open SingleShape (letter)
open SinglePower (times)
open SingleDiagonal (iter run_iter)
open SingleIterate (safe_times store)
open TriadRows (Row hole)
open LastBlock (basis)

inductive Guard (i : Bool) : Row → Prop
  | leaf : Guard i (letter i)
  | applied {p} : SingleStack.absent p → Guard i (.fork (letter (!i)) p)
  | join {p q} : Guard i p → Guard i q → Guard i (.fork p q)

def rule (i : Bool) (j : Nat) (q : Row) : Row :=
  .fork (times Body.fork (letter i) hole (j+1)) q

theorem absent (g : Guard i q) : SingleStack.absent q := by
  induction g with
  | leaf => cases i <;> rfl
  | applied a => exact Bool.and_eq_true_iff.mpr ⟨by cases i <;> rfl,a⟩
  | join _ _ h k => exact Bool.and_eq_true_iff.mpr ⟨h,k⟩

theorem all_safe (h : SingleStack.absent q) (f : Safe c a) (g : Safe c b) :
    Safe c (run a b z q) := by
  induction q with
  | leaf e => match e with
    | none => contradiction
    | some none => exact g
    | some (some none) => exact f
  | fork _ _ x y =>
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    exact .ap (x s) (y t)

theorem locked (g : Guard i q) (h : Safe c a) :
    Safe c (if i then run F a z q else run a F z q) := by
  induction g with
  | leaf => cases i <;> exact h
  | applied => cases i <;> exact .over
  | join _ _ f g => cases i <;> exact .ap f g

theorem expand (i : Bool) (j : Nat) (q : Row) :
    run a b z (rule i j q) =
      iter (run a b z (letter i)) z (j+1) ⋄ run a b z q := by
  unfold rule
  rw [run,run_iter]
  rfl

theorem exposed (i : Bool) (j : Nat) (q : Row) (e : run a b z (letter i) = F) :
    Later (rule i j q) (.u ⋄ a ⋄ b ⋄ z) := by
  apply (later_step .u).mpr
  rw [expand,e]
  exact ⟨0,_,.done,rfl⟩

theorem checked (g : Guard i q) (j : Nat) : RuleOK (rule i j q) := by
  intro a b z h
  rw [expand]
  cases h with
  | lock ab no =>
    have t : closed (run a b F (letter i)) := by
      cases i
      · exact ab.1.2
      · exact ab.2
    refine .ap (store j t ?_) (all_safe (absent g) (safe_closed ab.1.2) (safe_closed ab.2))
    intro v
    apply no
    apply (later_step .u).mpr
    rw [expand]
    exact later_ap v _
  | ap ab hz =>
    cases ab with
    | lock a' no =>
      cases i with
      | false =>
        have t : Safe (rule false j q) a := safe_closed a'.2
        exact .ap (safe_times _ t hz) (locked (z := z) g t)
      | true => exact (no (earlier (exposed true j q rfl))).elim
    | ap ua hb =>
      cases ua with
      | lock _ no =>
        cases i with
        | false => exact (no (earlier (earlier (exposed false j q rfl)))).elim
        | true => exact .ap (safe_times _ hb hz) (locked (z := z) g hb)
      | ap _ ha =>
        refine .ap (safe_times _ ?_ hz) (all_safe (absent g) ha hb)
        cases i
        · exact ha
        · exact hb

theorem blocked (g : Guard i q) (j : Nat) : ¬ Complete (basis (rule i j q)) :=
  fails (checked g j)

def other (i : Bool) (l n : Nat) :=
  times Body.fork (letter i) (SingleIterate.next (letter (!i)) (letter i) Body.fork n) l

theorem guarded (i : Bool) (l n : Nat) : Guard i (other i l (n+1)) := by
  induction l with
  | zero =>
    induction n with
    | zero => exact .applied (by cases i <;> rfl)
    | succ n ih => exact .join ih .leaf
  | succ l ih => exact .join .leaf ih

theorem tail (i : Bool) (l : Nat) : SingleBuried.Tail i (other i (l+1) 0) := by
  induction l with
  | zero => exact .pair
  | succ _ ih => exact .join .leaf ih

/-- Entire two-branch family (a^(j+1) x) (a^l (b {a}^n)). -/
theorem branches (i : Bool) (j l n : Nat) :
    ¬ Complete (basis (rule i j (other i l n))) := by
  cases n with
  | succ n => exact blocked (guarded i l n) j
  | zero =>
    cases l with
    | zero => exact SinglePower.blocked i j
    | succ l =>
      cases j with
      | zero => exact SingleDiagonal.blocked i l
      | succ j => exact SingleBuried.blocked (tail i l) j

end FrontierResearch.SingleShield
