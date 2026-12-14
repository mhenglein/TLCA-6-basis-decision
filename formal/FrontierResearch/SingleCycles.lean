import FrontierResearch.SingleBack

/-! A correction phase with e=0 loses no operands. With e=1 it loses at most one. Reserve two further operands for the last phase. -/
namespace FrontierResearch.SingleCycles
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleBack SingleDeck
open SingleLine (Valid send controls)

def Strict (s : Spec) := 2 ≤ s.J ∧ s.J < s.R

def repeatOp (s : Spec) (e : Nat) : Nat → Terms
  | 0 => []
  | n+1 => phase s e ++ repeatOp s e n

def extra (s : Spec) := s.J * M s - s.R
def Correct (s : Spec) (ops : Terms) :=
  ∀ (y : T 1) (t : Terms), t.length = extra s → Conv (app (send s.J ops y) t) y

def mixed (s : Spec) (b a c : Nat) :=
  copies k b ++ repeatOp s 1 a ++ repeatOp s 0 c ++ [k]

inductive Shape (s : Spec) : Terms → Prop
  | plain (n : Nat) (h : s.m = 1 → s.J = 1 → n = 1) : Shape s (copies k n)
  | varied (u : Strict s) (b a c : Nat) : Shape s (mixed s b a c)

theorem validAppend {s : Spec} {u v : Terms} (a : Valid (row s.toCounts s.m) u)
    (b : Valid (row s.toCounts s.m) v) : Valid (row s.toCounts s.m) (u ++ v) := by
  intro x h
  rcases List.mem_append.mp h with e | e
  · exact a x e
  · exact b x e

theorem validCopies (s : Spec) (n : Nat) : Valid (row s.toCounts s.m) (copies k n) := by
  intro x h
  exact (List.mem_replicate.mp h).2.symm ▸ old_k _

theorem validRepeat (s : Spec) (e n : Nat) : Valid (row s.toCounts s.m) (repeatOp s e n) := by
  induction n with
  | zero => exact fun a h => nomatch h
  | succ n ih => exact validAppend (known s e) ih

theorem valid {s : Spec} {ops : Terms} (h : Shape s ops) :
    Valid (row s.toCounts s.m) ops := by
  cases h with
  | plain n => exact validCopies s n
  | varied _ b a c =>
    exact validAppend (validAppend (validAppend (validCopies s b) (validRepeat s 1 a))
      (validRepeat s 0 c)) (validCopies s 1)

theorem gain {s : Spec} (h : Strict s) : M s ≤ delta s := by
  obtain ⟨a,b⟩ := h
  have t := s.pos
  have v : 2*(M s-2) ≤ delta s := Nat.mul_le_mul_right _ a
  have u : 4 ≤ M s := by unfold M; omega
  omega

theorem cycles (s : Spec) (v : Strict s) (e n : Nat) (he : e ≤ 1) (y : T 1) (t : Terms)
    (h : 3 ≤ t.length) (q : 2 + n*e ≤ t.length) :
    ∃ l : Terms, l.length + n*M s + n*e = t.length + n*delta s ∧
      Conv (app (send s.J (repeatOp s e n) y) t) (app y l) := by
  induction n generalizing y with
  | zero => exact ⟨t,by rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.add_zero],.refl _⟩
  | succ n ih =>
    rw [Nat.succ_mul] at q
    obtain ⟨l,d,f⟩ := ih (send s.J (phase s e) y) (by omega)
    have a := Nat.mul_le_mul_left n (gain v)
    have g : 3 ≤ l.length := by
      cases e with
      | zero => rw [Nat.mul_zero] at d; omega
      | succ e => omega
    obtain ⟨w,p,r⟩ := perform s e he y l g
    rw [repeatOp,SingleLine.forward]
    exact ⟨w,by rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]; omega,f.trans r⟩

theorem above (s : Spec) : s.R + s.J ≤ s.J * M s := by
  have u := rise s s.R
  have n := Nat.mul_le_mul_left s.J s.pos
  rw [Nat.mul_one] at n
  rw [M,Nat.mul_add]
  omega

theorem plenty (s : Spec) (v : Strict s) : s.J+1 ≤ extra s - s.J := by
  obtain ⟨a,b⟩ := v
  have u := Nat.mul_le_mul_right s.R a
  have n := Nat.mul_le_mul_left s.J s.pos
  rw [Nat.mul_one] at n
  rw [extra,M,Nat.mul_add]
  omega

theorem correct (s : Spec) (v : Strict s) (b a c : Nat) (f : a+c = s.J)
    (p : a < s.J) (k : s.J*(b+1)+s.R+a = s.J * delta s) :
    Correct s (mixed s b a c) := by
  intro y t h
  have j := v.1
  have t0 := above s
  have u := plenty s v
  let z := t.drop s.J
  have len : z.length = extra s - s.J := by rw [List.length_drop,h]
  let x := pad (s.J*b) y
  obtain ⟨l,r,o⟩ := cycles s v 0 c (by decide) (send s.J (repeatOp s 1 a) x)
    z (by omega) (by rw [Nat.mul_zero];omega)
  rw [Nat.mul_zero] at r
  have g := Nat.mul_le_mul_left c (gain v)
  obtain ⟨w,q,d⟩ := cycles s v 1 a (by decide) x l (by omega) (by rw [Nat.mul_one];omega)
  rw [Nat.mul_one] at q
  have t1 : w.length = s.J*b := by
    have e : a*M s+c*M s = s.J*M s := by rw [← Nat.add_mul,f]
    have e1 : a*delta s+c*delta s = s.J*delta s := by rw [← Nat.add_mul,f]
    rw [Nat.mul_succ] at k
    unfold extra at h len u
    omega
  rw [mixed,SingleLine.forward,SingleLine.forward,SingleLine.forward,SingleLine.pads,send,send]
  exact (discard (d := s.J) _ t (by unfold extra at h; omega)).trans (o.trans (d.trans (erase y _ t1)))

theorem round (s : Spec) : ∃ a q : Nat, a < s.J ∧ q ≤ s.R ∧ s.R+a = s.J*q := by
  have j := s.one
  have t := s.two
  have b := Nat.mod_lt (s.R-1) j
  have z := Nat.mod_add_div (s.R-1) s.J
  have r := Nat.div_le_self (s.R-1) s.J
  exact ⟨s.J-((s.R-1)%s.J+1),(s.R-1)/s.J+1,by omega,by omega,by rw [Nat.mul_succ]; omega⟩

theorem choose (s : Spec) : ∃ ops : Terms, Shape s ops ∧ Correct s ops := by
  obtain ⟨a,q,p,b,e⟩ := round s
  have u := s.two
  have j := s.one
  have m := s.pos
  by_cases t : a = 0
  · subst a
    rw [Nat.add_zero] at e
    refine ⟨_,.plain (M s-q) ?_,?_⟩
    · intro em ej
      rw [ej,Nat.one_mul] at e
      rw [M,em]
      omega
    · intro y l h
      rw [SingleLine.pads]
      exact erase y _ (by rw [h,extra,Nat.mul_sub,e])
  · have v : Strict s := by
      have l := s.le
      have r : s.J ≠ s.R := by
        intro eq
        rw [← eq] at e
        match q with
        | 0 => rw [Nat.mul_zero] at e; omega
        | 1 => rw [Nat.mul_one] at e; omega
        | n+2 =>
          have w := Nat.mul_le_mul_left s.J (show 2 ≤ n+2 by omega)
          omega
      exact ⟨by omega,by omega⟩
    have g := gain v
    have ne : q < delta s := by have : M s = s.m+s.R := rfl; omega
    refine ⟨_,.varied v (delta s-q-1) a (s.J-a),correct s v _ _ _ (by omega) p ?_⟩
    rw [show delta s - q - 1 + 1 = delta s-q by omega,Nat.add_assoc,e,← Nat.mul_add]
    rw [Nat.sub_add_cancel (Nat.le_of_lt ne)]

end FrontierResearch.SingleCycles
