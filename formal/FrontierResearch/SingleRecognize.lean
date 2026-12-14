import FrontierResearch.SingleDirect
import FrontierResearch.SingleEqual

/-! Recognize a two-list body and count first-binder leaves, in linear
time. Sufficiency here is stated with the outstanding powers
premise explicit. The negative branch is unconditional. -/
namespace FrontierResearch.SingleRecognize
open SingleDirect (Clean power)
open SingleShield (other)
open SingleFour (count)
open SingleDecision (copies)
open SingleMany (rule)
open SingleIterate (next)
open SinglePower (times)
open TriadRows (Row kr gr hole)
open LastBlock (basis)

def prefixOK : Row → Bool
  | .leaf (some none) => true
  | .fork p (.leaf (some (some none))) => prefixOK p
  | _ => false

def chainOK : Row → Bool
  | .leaf none => true
  | .fork (.leaf (some (some none))) q => chainOK q
  | _ => false

def bodyOK : Row → Bool
  | .fork p (.leaf (some (some none))) => bodyOK p
  | .fork p (.fork (.leaf (some (some none))) q) => prefixOK p && chainOK q
  | _ => false

def accepts (i : Bool) : Row → Bool
  | .fork p (.leaf (some (some none))) => !i && bodyOK p && decide (1 < count false p)
  | _ => false

theorem front (h : prefixOK c) : ∃ m, c = other false 0 m := by
  induction c with
  | leaf a => match a with
    | none | some (some none) => contradiction
    | some none => exact ⟨0,rfl⟩
  | fork p q f _ =>
    cases q with
    | fork => contradiction
    | leaf a => match a with
      | none | some none => contradiction
      | some (some none) =>
        obtain ⟨m,rfl⟩ := f h
        exact ⟨m+1,rfl⟩

theorem inside (h : chainOK c) : ∃ j, c = power false j := by
  induction c with
  | leaf a => match a with
    | none => exact ⟨0,rfl⟩
    | some _ => contradiction
  | fork p q _ g =>
    cases p with
    | fork => contradiction
    | leaf a => match a with
      | none | some none => contradiction
      | some (some none) =>
        obtain ⟨j,rfl⟩ := g h
        exact ⟨j+1,rfl⟩

theorem main (h : bodyOK c) : ∃ m j r, Body.fork c kr = rule m (j+1) r := by
  induction c with
  | leaf => contradiction
  | fork p q f _ =>
    cases q with
    | leaf a => match a with
      | none | some none => contradiction
      | some (some none) =>
        obtain ⟨m,j,r,e⟩ := f h
        exact ⟨m,j,r+1,congrArg (fun z => Body.fork z kr) e⟩
    | fork q z =>
      cases q with
      | fork => contradiction
      | leaf a => match a with
        | none | some none => contradiction
        | some (some none) =>
          obtain ⟨t,u⟩ := Bool.and_eq_true_iff.mp h
          obtain ⟨m,rfl⟩ := front t
          obtain ⟨j,rfl⟩ := inside u
          exact ⟨m,j,0,rfl⟩

theorem length (m j r : Nat) : count false (rule m (j+1) r) = m+j+r+2 := by
  have a : count false (next gr kr Body.fork m) = m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [next,count,ih]; rfl
  have b : count false (times Body.fork kr hole j) = j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [times,count,ih,Nat.add_comm]; rfl
  induction r with
  | zero =>
    rw [rule,SingleSeries.rule,count,count,times,count,count,a,b]
    change m+(1+j)+1 = _
    omega
  | succ r ih =>
    rw [rule,count,ih]
    change m+j+r+2+1 = _
    omega

theorem parse (h : accepts i c) :
    i = false ∧ ∃ m j r, c = rule m (j+1) r ∧ 0 < m+j+r := by
  cases c with
  | leaf => contradiction
  | fork p q =>
    cases q with
    | fork => contradiction
    | leaf a => match a with
      | none | some none => contradiction
      | some (some none) =>
        simp only [accepts,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
        obtain ⟨m,j,r,e⟩ := main h.1.2
        have u := length m j r
        rw [← e,count] at u
        change count false p + 1 = _ at u
        exact ⟨h.1.1,m,j,r,e,by omega⟩

theorem generate (m j r : Nat) (s : 0 < m+j+r) : accepts false (rule m (j+1) r) := by
  have t : ∃ p, rule m (j+1) r = .fork p kr ∧ bodyOK p := by
    clear s
    induction r with
    | zero =>
      have a : prefixOK (next gr kr Body.fork m) := by
        induction m with
        | zero => rfl
        | succ _ ih => exact ih
      have b : chainOK (times Body.fork kr hole j) := by
        induction j with
        | zero => rfl
        | succ _ ih => exact ih
      exact ⟨_,rfl,Bool.and_eq_true_iff.mpr ⟨a,b⟩⟩
    | succ r ih =>
      obtain ⟨p,e,t⟩ := ih
      rw [rule,e]
      exact ⟨_,rfl,t⟩
  obtain ⟨p,e,t⟩ := t
  have u := length m j r
  rw [e,count] at u
  change count false p + 1 = _ at u
  rw [e]
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨rfl,t⟩,decide_eq_true (by omega)⟩

theorem necessary (h : Clean i c) (x : copies c = 1) (b : count (!i) c = 1)
    (v : Complete (basis c)) : accepts i c := by
  obtain ⟨rfl,m,j,r,rfl,_⟩ := (SingleDirect.criterion h x b).mp v
  apply generate
  by_cases e : m+j+r = 0
  · have a : m = 0 := by omega
    have s : j = 0 := by omega
    have t : r = 0 := by omega
    subst m j r
    exact False.elim (Nat.lt_irrefl 0 ((SingleEqual.complete 0).mp v))
  omega

def Powers := ∀ m j r, 0 < m+j+r → Complete (basis (rule m (j+1) r))

theorem sufficient (all : Powers) (h : accepts i c) : Complete (basis c) := by
  obtain ⟨_,m,j,r,rfl,s⟩ := parse h
  exact all _ _ _ s

theorem decision (all : Powers) (h : Clean i c) (x : copies c = 1) (b : count (!i) c = 1) :
    Complete (basis c) ↔ accepts i c :=
  ⟨necessary h x b,sufficient all⟩

end FrontierResearch.SingleRecognize
