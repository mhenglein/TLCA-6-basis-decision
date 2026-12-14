import FrontierResearch.SingleStore

/-! Both orders of T,B in (T^(j+1) x) (B T ... T), with at least
one argument after B. For zero arguments use SinglePower. -/
namespace FrontierResearch.SingleIterate
open SingleTrace SingleHead SingleShape SingleStore
open SinglePower (times run_times)
open TriadRows (Row hole)
open LastBlock (basis)

def next (p t : α) (op : α → α → α) : Nat → α
  | 0 => p
  | n+1 => op (next p t op n) t

def rule (i : Bool) (j n : Nat) : Row :=
  .fork (times Body.fork (letter i) hole (j+1))
    (next (letter (!i)) (letter i) Body.fork n)

theorem read (p t : Row) (n : Nat) :
    run a b z (next p t Body.fork n) = next (run a b z p) (run a b z t) Raw.ap n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next,run,ih]; rfl

theorem unfold_rule (i : Bool) (j n : Nat) :
    run a b z (rule i j n) =
      times Raw.ap (run a b z (letter i)) z (j+1) ⋄
      next (run a b z (letter (!i))) (run a b z (letter i)) Raw.ap n := by
  unfold rule
  rw [run,run_times,read]

theorem safe_next (n : Nat) (p : Safe c b) (q : Safe c t) :
    Safe c (next b t Raw.ap n) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact .ap ih q

theorem applied (n : Nat) (q : Safe c t) : Safe c (next F t Raw.ap (n+1)) := by
  induction n with
  | zero => exact .over
  | succ _ ih => exact .ap ih q

theorem safe_times (j : Nat) (p : Safe c t) (q : Safe c z) :
    Safe c (times Raw.ap t z j) := by
  induction j with
  | zero => exact q
  | succ _ ih => exact .ap p ih

theorem enter (j : Nat) (h : Later c (t ⋄ F)) :
    Later c (times Raw.ap t F (j+1)) := by
  induction j with
  | zero => exact h
  | succ j ih => exact replace h (.ap .same (.win ih))

theorem store (j : Nat) (h : closed t) (n : ¬ Later c (times Raw.ap t F (j+1))) :
    Safe c (times Raw.ap t F (j+1)) := by
  have q : Safe c (t ⋄ F) := .lock h (fun e => n (enter j e))
  have shift : times Raw.ap t F (j+1) = times Raw.ap t (t ⋄ F) j := by
    clear n
    induction j with
    | zero => rfl
    | succ _ ih => exact congrArg (Raw.ap t) ih
  rw [shift]
  exact safe_times j (safe_closed h) q

theorem exposes (i : Bool) (j n : Nat) (e : run a b z (letter i) = F) :
    Later (rule i j n) (.u ⋄ a ⋄ b ⋄ z) := by
  apply (later_step .u).mpr
  rw [unfold_rule,e]
  exact ⟨0,_,.done,rfl⟩

theorem checked (i : Bool) (j n : Nat) : RuleOK (rule i j (n+1)) := by
  intro a b z h
  cases h with
  | lock ab no =>
    have t : closed (run a b F (letter i)) := by
      cases i
      · exact ab.1.2
      · exact ab.2
    have g : closed (run a b F (letter (!i))) := by
      cases i
      · exact ab.2
      · exact ab.1.2
    rw [unfold_rule]
    refine .ap (store j t ?_) (safe_next _ (safe_closed g) (safe_closed t))
    intro v
    apply no
    apply (later_step .u).mpr
    rw [unfold_rule]
    exact later_ap v _
  | ap ab hz =>
    cases ab with
    | lock a' no =>
      cases i with
      | false =>
        rw [unfold_rule]
        have q : Safe (rule false j (n+1)) a := safe_closed a'.2
        exact .ap (safe_times _ q hz) (applied _ q)
      | true => exact (no (earlier (exposes true j (n+1) rfl))).elim
    | ap ua hb =>
      cases ua with
      | lock _ no =>
        cases i with
        | false => exact (no (earlier (earlier (exposes false j (n+1) rfl)))).elim
        | true =>
          rw [unfold_rule]
          exact .ap (safe_times _ hb hz) (applied _ hb)
      | ap _ ha =>
        rw [unfold_rule]
        cases i with
        | false => exact .ap (safe_times _ ha hz) (safe_next _ hb ha)
        | true => exact .ap (safe_times _ hb hz) (safe_next _ ha hb)

theorem blocked (i : Bool) (j n : Nat) : ¬ Complete (basis (rule i j n)) := by
  cases n with
  | zero => exact SinglePower.blocked i j
  | succ n => exact fails (checked i j n)

end FrontierResearch.SingleIterate
