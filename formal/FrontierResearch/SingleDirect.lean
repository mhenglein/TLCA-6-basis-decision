import FrontierResearch.SingleShield

/-! With one x and one b, assume no a-headed subterm takes a as a
direct operand, in any argument position. No typing assumption. -/
namespace FrontierResearch.SingleDirect
open SingleDecision (copies)
open SingleFour (count)
open SingleShape (letter)
open SinglePower (times)
open SingleIterate (next)
open SingleShield (other)
open SingleGuard (scan join guarded)
open TriadRows (Row hole)
open LastBlock (basis)

def root : Row → Row
  | .leaf v => .leaf v
  | .fork p _ => root p

def Clean (i : Bool) : Row → Prop
  | .leaf _ => True
  | .fork p q => Clean i p ∧ Clean i q ∧ (root p = letter i → q ≠ letter i)

def Bare : Row → Prop
  | .leaf _ => True
  | .fork p q => Bare p ∧ Bare q ∧ p ≠ hole

theorem absent (h : copies c = 0) :
    SingleStack.absent c ∧ scan .safe .safe .bare c = .safe ∧ Bare c := by
  induction c with
  | leaf v => match v with
    | none => contradiction
    | some none | some (some none) => exact ⟨rfl,rfl,trivial⟩
  | fork a b f g =>
    rw [copies] at h
    obtain ⟨s,d,x⟩ := f (by omega)
    obtain ⟨t,e,y⟩ := g (by omega)
    refine ⟨Bool.and_eq_true_iff.mpr ⟨s,t⟩,?_,x,y,?_⟩
    · rw [scan,d,e]; rfl
    · rintro rfl
      contradiction

theorem hole_test (p : Row) : p = hole ∨ p ≠ hole := by
  cases p with
  | leaf v => match v with
    | none => exact .inl rfl
    | some _ => exact .inr (by intro e; cases e)
  | fork => exact .inr (by intro e; cases e)

theorem protect (h : copies c = 1) : guarded c ∨ Bare c := by
  induction c with
  | leaf => exact .inr trivial
  | fork a b f g =>
    rw [copies] at h
    rcases hole_test a with v | v
    · subst a
      left
      unfold guarded
      rw [scan]
      rfl
    by_cases e : copies b = 0
    · obtain ⟨_,d,y⟩ := absent e
      rcases f (by omega) with k | x
      · left
        unfold guarded at k ⊢
        rw [scan,d]
        cases t : scan .safe .safe .bare a <;> rw [t] at k <;> first | rfl | contradiction
      · exact .inr ⟨x,y,v⟩
    obtain ⟨_,d,x⟩ := absent (c := a) (by omega)
    rcases g (by omega) with k | y
    · left
      unfold guarded at k ⊢
      rw [scan,d]
      cases t : scan .safe .safe .bare b <;> rw [t] at k <;> first | rfl | contradiction
    · exact .inr ⟨x,y,v⟩

theorem singleton (h : Clean i c) (x : copies c = 0) (b : count (!i) c = 0) :
    c = letter i := by
  induction c with
  | leaf v =>
    match v with
    | none => contradiction
    | some none | some (some none) => cases i <;> first | rfl | contradiction
  | fork p q f g =>
    rw [copies] at x
    rw [count] at b
    have a := f h.1 (by omega) (by omega)
    have d := g h.2.1 (by omega) (by omega)
    exact (h.2.2 (by rw [a]; cases i <;> rfl) d).elim

def power (i : Bool) (j : Nat) := times Body.fork (letter i) hole j

theorem chain (h : Clean i c) (x : copies c = 1) (b : count (!i) c = 0)
    (v : Bare c) : ∃ j, c = power i j := by
  induction c with
  | leaf w => match w with
    | none => exact ⟨0,rfl⟩
    | some _ => contradiction
  | fork p q f g =>
    rw [copies] at x
    rw [count] at b
    by_cases e : copies p = 0
    · obtain ⟨j,rfl⟩ := g h.2.1 (by omega) (by omega) v.2.1
      rw [singleton h.1 e (by omega)]
      exact ⟨j+1,rfl⟩
    have z := singleton h.2.1 (by omega) (by omega)
    obtain ⟨j,rfl⟩ := f h.1 (by omega) (by omega) v.1
    cases j with
    | zero => exact (v.2.2 rfl).elim
    | succ j => exact (h.2.2 (by cases i <;> rfl) z).elim

theorem branch (h : Clean i c) (x : copies c = 0) (b : count (!i) c = 1) :
    ∃ l n, c = other i l n := by
  induction c with
  | leaf w =>
    match w with
    | none => contradiction
    | some none | some (some none) => cases i <;> first | exact ⟨0,0,rfl⟩ | contradiction
  | fork p q f g =>
    rw [copies] at x
    rw [count] at b
    by_cases e : count (!i) p = 0
    · obtain ⟨l,n,rfl⟩ := g h.2.1 (by omega) (by omega)
      rw [singleton h.1 (by omega) e]
      exact ⟨l+1,n,rfl⟩
    have z := singleton h.2.1 (by omega) (by omega)
    obtain ⟨l,n,rfl⟩ := f h.1 (by omega) (by omega)
    cases l with
    | zero => rw [z]; exact ⟨0,n+1,rfl⟩
    | succ l => exact (h.2.2 (by cases i <;> rfl) z).elim

def form (i : Bool) (m j r : Nat) :=
  next (.fork (other i 0 m) (power i j)) (letter i) Body.fork r

theorem requires (h : Clean i c) (x : copies c = 1) (b : count (!i) c = 1)
    (v : Bare c) (z : root c ≠ letter i) : ∃ m j r, c = form i m j r := by
  induction c with
  | leaf w => match w with
    | none => contradiction
    | some _ => contradiction
  | fork p q f _ =>
    rw [copies] at x
    rw [count] at b
    have l : count (!i) p = 1 := by
      by_cases e : count (!i) p = 0
      · exfalso
        apply z
        change root p = _
        by_cases a : copies p = 0
        · rw [singleton h.1 a e]; cases i <;> rfl
        obtain ⟨j,d⟩ := chain h.1 (by omega) e v.1
        cases j with
        | zero => exact (v.2.2 d).elim
        | succ _ => rw [d]; cases i <;> rfl
      omega
    by_cases e : copies p = 0
    · obtain ⟨a,m,rfl⟩ := branch h.1 e l
      obtain ⟨j,rfl⟩ := chain h.2.1 (by omega) (by omega) v.2.1
      cases a with
      | zero => exact ⟨m,j,0,rfl⟩
      | succ _ => exact (z (by cases i <;> rfl)).elim
    obtain ⟨m,j,r,rfl⟩ := f h.1 (by omega) l v.1 z
    rw [singleton h.2.1 (by omega) (by omega)]
    exact ⟨m,j,r+1,rfl⟩

theorem shape (h : Clean i c) (x : copies c = 1) (b : count (!i) c = 1)
    (pos : Complete (basis c)) : ∃ m j r, c = form i m j (r+1) := by
  have v := (protect x).resolve_left (fun a => SingleGuard.guarded_fails a pos)
  cases c with
  | leaf w => match w with
    | none => contradiction
    | some _ => contradiction
  | fork p q =>
    rw [copies] at x
    rw [count] at b
    have l : copies p = 1 := by
      have a : copies p ≠ 0 :=
        fun s => SingleStack.last_fails (c := .fork p q) (absent s).1 pos
      omega
    by_cases d : count (!i) p = 0
    · obtain ⟨j,rfl⟩ := chain h.1 l d v.1
      obtain ⟨a,n,rfl⟩ := branch h.2.1 (by omega) (by omega)
      cases j with
      | zero => exact (v.2.2 rfl).elim
      | succ j => exact (SingleShield.branches i j a n pos).elim
    have e := singleton h.2.1 (by omega) (by omega)
    obtain ⟨m,j,r,rfl⟩ := requires h.1 l (by omega) v.1 (fun f => h.2.2 f e)
    rw [e]
    exact ⟨m,j,r,rfl⟩

theorem flat (i : Bool) (m r : Nat) : ¬ Complete (basis (form i m 0 r)) := by
  apply SingleStack.shallow_fails
  have t : SingleStack.shallow (other i 0 m) := by
    induction m with
    | zero => cases i <;> rfl
    | succ _ ih => exact Bool.and_eq_true_iff.mpr ⟨ih,by cases i <;> rfl⟩
  induction r with
  | zero => exact Bool.and_eq_true_iff.mpr ⟨t,rfl⟩
  | succ _ ih => exact Bool.and_eq_true_iff.mpr ⟨ih,by cases i <;> rfl⟩

theorem reverse (m j r : Nat) : ¬ Complete (basis (form true m (j+1) r)) := by
  have p : SinglePrefix.Prefix (other true 0 m) := by
    induction m with
    | zero => exact .first
    | succ _ ih => exact .ap ih .b
  have w : SinglePrefix.Other (power true j) := by
    induction j with
    | zero => exact .x
    | succ _ ih => exact .ap .b ih
  have f : SinglePrefix.Prefix (form true m (j+1) r) := by
    induction r with
    | zero => exact .ap p (.ap .b w)
    | succ _ ih => exact .ap ih .b
  exact SinglePrefix.blocked f []

theorem convert (m j r : Nat) :
    form false m j (r+1) = SingleMany.rule m j r := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg (fun z => Body.fork z (letter false)) ih

/-- No typing or multiplicity bound. The only remaining question on
this syntax is the exact closed projection of the two-list family. -/
theorem criterion (h : Clean i c) (x : copies c = 1) (b : count (!i) c = 1) :
    Complete (basis c) ↔ i = false ∧ ∃ m j r, c = SingleMany.rule m (j+1) r ∧
      SingleProbe.Test c ((r+1)/(j+1)+1) := by
  constructor
  · intro pos
    obtain ⟨m,j,r,rfl⟩ := shape h x b pos
    cases j with
    | zero => exact (flat i m _ pos).elim
    | succ j =>
      cases i with
      | true => exact (reverse m j _ pos).elim
      | false =>
        rw [convert] at pos ⊢
        exact ⟨rfl,m,j,r,rfl,(SingleCriterion.earlier m j r).mp pos⟩
  · rintro ⟨_,m,j,r,rfl,t⟩
    exact (SingleCriterion.earlier m j r).mpr t

end FrontierResearch.SingleDirect
