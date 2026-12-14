import FrontierResearch.SingleAdjacent

/-! Track the order of paired controls. With one leading copy each phase is even. With two or more, U accepts any successor. -/
namespace FrontierResearch.SingleBands
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleBack SingleCycles SingleAdjacent
open SingleLine (controls)

def Short (s : Spec) := s.m = 1 ∧ s.J = 1

structure Resets (s : Spec) (l f : T 1) : Prop where
  init : ∀ a, Reset f (op s ⬝ l) a
  correction : Strict s → ∀ e, e ≤ 1 → ∀ a, Reset f (top s e) a
  kk : Reset f k k
  ku : Reset f k (op s)
  uu : Reset f (op s) (op s)
  uk : ¬ Short s → Reset f (op s) k
  universal : 2 ≤ s.m → ∀ x, Reset f (op s) x

variable {s : Spec} {l f : T 1}

def plus (s : Spec) (d b : Nat) :=
  copies k (b*s.R) ++ (copies (op s) s.R ++ copies (op s) s.R) ++ copies k (d*s.R)

theorem core (v : Resets s l f) (h : ¬ Short s) (d b : Nat) : Safe f (plus s d b) := by
  simp only [plus,List.append_assoc]
  exact constant _ v.kk (starts v.ku (Nat.le_trans (by decide) s.two) _)
    (constant _ v.uu (starts v.uu (Nat.le_trans (by decide) s.two) _)
      (constant _ v.uu (finish (v.uk h) _) (endSame _ v.kk)))

theorem phaseSafe (v : Resets s l f) (u : Strict s) (he : e ≤ 1)
    {t : Terms} (q : Safe f t) (a : Touches f (op s) t) :
    Safe f (controls s.R (phase s e) ++ t) := by
  rw [controlsPhase,List.append_assoc,List.append_assoc]
  have w := v.correction u e he
  exact constant _ (w _) (any w _)
    (constant _ v.kk (starts v.ku (Nat.le_trans (by decide) s.two) _) (constant _ v.uu a q))

theorem aligned (u : s.m = 1) (e : Nat) : Even (controls s.R (phase s e)) := by
  unfold Even
  rw [controlsPhase,List.length_append,List.length_append,size,size,size]
  have v : M s*s.R % 2 = 0 := by
    rw [M,u,Nat.mul_mod]
    have w : s.R % 2 = 0 ∨ s.R % 2 = 1 := by omega
    rcases w with h | h
    · rw [h,Nat.mul_zero]
    · rw [h,Nat.mul_one]; omega
  omega

theorem repeatOne (v : Resets s l f) (u : Strict s) (a : s.m = 1) (he : e ≤ 1)
    {t : Terms} (q : Paired f t) (n : Nat) :
    Paired f (controls s.R (repeatOp s e n) ++ t) := by
  have w := phaseSafe v u he (t := []) trivial trivial
  rw [List.append_nil] at w
  have b := aligned a e
  induction n generalizing t with
  | zero => exact q
  | succ n ih =>
    rw [repeatOp,SingleLine.reverse,List.append_assoc]
    exact ih (pass b (test w b) q)

theorem repeatMany (v : Resets s l f) (u : Strict s) (a : 2 ≤ s.m) (he : e ≤ 1)
    {t : Terms} (q : Safe f t) (n : Nat) :
    Safe f (controls s.R (repeatOp s e n) ++ t) := by
  induction n generalizing t with
  | zero => exact q
  | succ n ih =>
    rw [repeatOp,SingleLine.reverse,List.append_assoc]
    exact ih (phaseSafe v u he q (any (v.universal a) _))

theorem mixed (v : Resets s l f) (u : Strict s) (b a c d : Nat) :
    Paired f (controls s.R (repeatOp s 0 c) ++
      (controls s.R (repeatOp s 1 a) ++ plus s d b)) := by
  have q := core v (by rintro ⟨_,h⟩; have := u.1; omega) d b
  have := s.pos
  by_cases h : s.m = 1
  · exact repeatOne v u h (by decide) (repeatOne v u h (by decide) (test q) _) _
  · have r : 2 ≤ s.m := by omega
    exact test (repeatMany v u r (by decide) (repeatMany v u r (by decide) q _) _)

def pack (s : Spec) (l : T 1) (ops : Terms) :=
  copies (op s ⬝ l) s.R ++ controls s.R ops ++ (copies (op s) s.R ++ copies (op s) s.R)

theorem paired (v : Resets s l f) {ops : Terms} (h : Shape s ops) (d : Nat) :
    Paired f (pack s l ops ++ copies k (d*s.R)) := by
  have a := SingleAdjacent.pair (v.init _) (v.init k) v.kk s.R
  cases h with
  | plain n w =>
    rw [pack,SingleLine.repeats]
    by_cases b : s.m = 1 ∧ s.J = 1
    · rw [w b.1 b.2,Nat.one_mul,List.append_assoc]
      refine pass (evenPair _ _ _) a ?_
      exact pass (evenPair _ _ _) (SingleAdjacent.pair v.uu v.uu v.uu _) (test (endSame _ v.kk))
    · rw [List.append_assoc (copies (op s ⬝ l) _),List.append_assoc (copies (op s ⬝ l) _)]
      exact test (constant _ (v.init _) (any v.init _) (core v b d n))
  | varied u b a1 c =>
    simp only [pack,SingleCycles.mixed,SingleLine.reverse,controls,SingleLine.repeats,
      List.nil_append,List.append_assoc]
    have e := pass (evenPair _ _ _) a (mixed v u b a1 c d)
    simp only [plus,List.append_assoc] at e
    exact e

def tower (s : Spec) (l : T 1) (ops : Terms) :=
  10*M s+20+(pack s l ops).length%2

theorem big (s : Spec) (l : T 1) (ops : Terms) : 10*M s ≤ tower s l ops := by
  unfold tower
  omega

theorem widthControls (r : Nat) (ops : Terms) : (controls r ops).length = ops.length*r := by
  induction ops with
  | nil => rw [controls,List.length_nil,Nat.zero_mul]
  | cons _ _ ih =>
    rw [controls,List.length_append,ih,size,List.length_cons,Nat.succ_mul]

theorem even (s : Spec) (l : T 1) (ops : Terms) :
    Even (pack s l ops ++ copies k (tower s l ops*s.R)) := by
  have e : (pack s l ops).length = (ops.length+3)*s.R := by
    simp only [pack,List.length_append,size,widthControls,Nat.add_mul]
    omega
  rw [Even,List.length_append,size,Nat.add_mod,Nat.mul_mod]
  have w : s.R % 2 = 0 ∨ s.R % 2 = 1 := by omega
  rcases w with h | h
  · rw [h,Nat.mul_zero,e,Nat.mul_mod _ s.R,h,Nat.mul_zero]
  · rw [h,Nat.mul_one,tower]
    omega

theorem resets (v : Resets s l f) {ops : Terms} (h : Shape s ops) :
    Back f (pack s l ops ++ copies k (tower s l ops*s.R)) :=
  paired v h _ (even _ _ _)

end FrontierResearch.SingleBands
