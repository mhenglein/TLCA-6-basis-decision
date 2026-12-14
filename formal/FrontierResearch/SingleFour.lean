import FrontierResearch.SingleGuard
import FrontierResearch.SingleFirstHead

/-! A finite corollary without a typing promise. Ternary bodies with
four leaves have five different parenthesizations. Check the five
separately using boolean reduction inside the kernel. -/
namespace FrontierResearch.SingleFour
open TriadRows (Row kr gr hole)
open LastBlock (basis)
open SingleShape (letter)

def size : Row → Nat
  | .leaf _ => 1
  | .fork a b => size a + size b

def count (i : Bool) : Row → Nat
  | .leaf none => 0
  | .leaf (some none) => if i then 1 else 0
  | .leaf (some (some none)) => if i then 0 else 1
  | .fork a b => count i a + count i b

def early (c : Row) :=
  SingleDecision.copies c = 1 ∧
    ((count false c = 2 ∧ count true c = 1) ∨ (count false c = 1 ∧ count true c = 2))

theorem total (c : Row) : size c = count false c + count true c + SingleDecision.copies c := by
  induction c with
  | leaf i => match i with
    | none | some none | some (some none) => rfl
  | fork _ _ h g =>
    rw [size,count,count,SingleDecision.copies,h,g]
    omega

theorem four (h : early c) : size c = 4 := by
  rw [total]
  rcases h with ⟨v,⟨s,t⟩ | ⟨s,t⟩⟩ <;> rw [v,s,t]

def same : Row → Row → Bool
  | .leaf none, .leaf none
  | .leaf (some none), .leaf (some none)
  | .leaf (some (some none)), .leaf (some (some none)) => true
  | .fork a b, .fork u v => same a u && same b v
  | _, _ => false

theorem read (h : same a b) : a = b := by
  induction a generalizing b with
  | leaf i =>
    cases b with
    | leaf j =>
      match i,j with
      | none, none | some none, some none | some (some none), some (some none) => rfl
      | none, some _ | some none, none | some (some none), none
      | some none, some (some none) | some (some none), some none =>
        contradiction
    | fork => match i with
      | none | some none | some (some none) => contradiction
  | fork _ _ f g =>
    cases b with
    | leaf => contradiction
    | fork =>
      obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp h
      rw [f m,g n]

def diagonal (i : Bool) : Row :=
  .fork (.fork (letter i) hole) (.fork (letter i) (letter (!i)))

def loop : Row := .fork (.fork gr (.fork kr hole)) gr

def residual (c : Row) :=
  c = diagonal false ∨ c = diagonal true ∨ c = loop

def exclude (c : Row) : Bool :=
  SingleStack.lastOnly c || SingleGuard.guarded c || SingleGuard.passes c ||
  SinglePath.bound 0 c || SinglePath.aligned false c || SingleFirstHead.covers c ||
  same c (SinglePower.rule false 1) || same c (SinglePower.rule true 1)

theorem no (h : exclude c) : ¬ Complete (basis c) := by
  simp only [exclude,Bool.or_eq_true] at h
  rcases h with ((((((a | a) | a) | a) | a) | a) | a) | a
  · exact SingleStack.last_fails a
  · exact SingleGuard.guarded_fails a
  · exact SingleGuard.fails a
  · exact SinglePath.weight a
  · exact SinglePath.odd a
  · exact SingleFirstHead.blocked a
  · rw [read a]; exact SinglePower.blocked _ _
  · rw [read a]; exact SinglePower.blocked _ _

def label (c : Row) := !(SingleDecision.copies c == 1 &&
  ((count false c == 2 && count true c == 1) || (count false c == 1 && count true c == 2))) ||
  exclude c || same c (diagonal false) || same c (diagonal true) || same c loop

theorem consequence (e : early c) (l : label c) (v : Complete (basis c)) : residual c := by
  have a : SingleDecision.copies c == 1 &&
      ((count false c == 2 && count true c == 1) || (count false c == 1 && count true c == 2)) := by
    simpa only [early,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] using e
  simp only [label,a,Bool.not_true,Bool.false_or,Bool.or_eq_true] at l
  rcases l with ((h | h) | h) | h
  · exact (no h v).elim
  · exact .inl (read h)
  · exact .inr (.inl (read h))
  · exact .inr (.inr (read h))

def each (f : Row → Bool) : Bool := f hole && f gr && f kr

theorem take (h : each f) (i : V 3) : f (.leaf i) := by
  match i with
  | none => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  | some none => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  | some (some none) => exact (Bool.and_eq_true_iff.mp h).2

def covers (t : Row → Row → Row → Row → Row) :=
  each fun a => each fun b => each fun c => each fun d => label (t a b c d)

theorem applies (h : covers t) (a b c d : V 3) :
    label (t (.leaf a) (.leaf b) (.leaf c) (.leaf d)) := take (take (take (take h a) b) c) d

theorem left : covers (fun a b c d => .fork (.fork (.fork a b) c) d) := by rfl
theorem inside : covers (fun a b c d => .fork (.fork a (.fork b c)) d) := by rfl
theorem center : covers (fun a b c d => .fork (.fork a b) (.fork c d)) := by rfl
theorem lastLeft : covers (fun a b c d => .fork a (.fork (.fork b c) d)) := by rfl
theorem lastRight : covers (fun a b c d => .fork a (.fork b (.fork c d))) := by rfl

theorem positive (c : Row) : 1 ≤ size c := by
  induction c with
  | leaf => exact Nat.le_refl 1
  | fork a b h _ => exact Nat.le_trans h (Nat.le_add_right _ _)

theorem one (h : size c = 1) : ∃ i, c = Body.leaf i := by
  cases c with
  | leaf => exact ⟨_,rfl⟩
  | fork a b =>
    have s := Nat.add_le_add (positive a) (positive b)
    rw [size] at h
    rw [h] at s
    exact (Nat.not_succ_le_self 1 s).elim

theorem two (h : size c = 2) : ∃ i j, c = Body.fork (.leaf i) (.leaf j) := by
  cases c with
  | leaf => cases h
  | fork a b =>
    rw [size] at h
    have ha := positive a
    have hb := positive b
    obtain ⟨i,rfl⟩ := one (c := a) (by omega)
    obtain ⟨j,rfl⟩ := one (c := b) (by omega)
    exact ⟨i,j,rfl⟩

theorem three (h : size c = 3) :
    ∃ i j l, c = Body.fork (.fork (.leaf i) (.leaf j)) (.leaf l) ∨
      c = Body.fork (.leaf i) (.fork (.leaf j) (.leaf l)) := by
  cases c with
  | leaf => cases h
  | fork a b =>
    rw [size] at h
    have ha := positive a
    have hb := positive b
    by_cases v : size b = 1
    · obtain ⟨i,j,rfl⟩ := two (c := a) (by omega)
      obtain ⟨l,rfl⟩ := one v
      exact ⟨i,j,l,.inl rfl⟩
    · obtain ⟨i,rfl⟩ := one (c := a) (by omega)
      obtain ⟨j,l,rfl⟩ := two (c := b) (by omega)
      exact ⟨i,j,l,.inr rfl⟩

theorem check (h : size c = 4) : label c := by
  cases c with
  | leaf => cases h
  | fork a b =>
    rw [size] at h
    have ha := positive a
    have hb := positive b
    by_cases v : size b = 1
    · obtain ⟨d,rfl⟩ := one v
      obtain ⟨i,j,l,rfl | rfl⟩ := three (c := a) (by omega)
      · exact applies left i j l d
      · exact applies inside i j l d
    by_cases u : size a = 1
    · obtain ⟨i,rfl⟩ := one u
      obtain ⟨j,l,d,rfl | rfl⟩ := three (c := b) (by omega)
      · exact applies lastLeft i j l d
      · exact applies lastRight i j l d
    obtain ⟨i,j,rfl⟩ := two (c := a) (by omega)
    obtain ⟨l,d,rfl⟩ := two (c := b) (by omega)
    exact applies center i j l d

theorem earlier (e : early c) (h : Complete (basis c)) : residual c :=
  consequence e (check (four e)) h

end FrontierResearch.SingleFour
