import FrontierResearch.RankMachine

/-! A packed ternary evaluator.  The first operand is decoded twice, while
the last operand selects one of the six ordinary application branches. -/
namespace FrontierResearch.PackedMachine

open T Parallel Diagonal
open Force (Erases)
open TriadSelect (selector sel1 sel2 sel4 app1 app2 app3 app4)
open RankMachine (choice tag)

def twice {α} (ap : α → α → α) (g k a : α) : α :=
  ap g (ap (ap g k) a)

def stage {α} (ap : α → α → α) (g k : α) (j : Nat) (d : α) : α :=
  twice ap g k (ap (twice ap g k (tag ap k j)) d)

def state {α} (ap : α → α → α) (k r : α) (j : Nat) (d : α) : α :=
  stage ap r k j d

def step {α} (ap : α → α → α) (a b k : α) : α :=
  let l := tag ap k 1
  let r := tag ap k 2
  let m := tag ap k 4
  let d := ap a r
  let f := ap d l
  let g := ap d r
  choice ap (ap a l)
    (stage ap d k 1 b)
    d
    (stage ap d k 3 (ap (twice ap d k d) b))
    (stage ap f k 4 (ap (twice ap f k g) b))
    (ap (ap (ap (ap f b) m) (ap (ap g b) m)) m)

def power {α} (ap : α → α → α) (f : α) : Nat → α → α
  | 0, x => x
  | n+1, x => ap f (power ap f n x)

def apply6 {α} (ap : α → α → α) (f a b c d e h : α) : α :=
  ap (ap (ap (ap (ap (ap f a) b) c) d) e) h

def program {α} (ap : α → α → α) (a b h : α) : α :=
  let w := ap h h
  let v := ap w h
  let u := ap v h
  apply6 ap h
    (power ap (ap (ap a a) a) 12 a)
    (power ap w 3 a)
    (power ap v 2 b)
    (ap u b)
    (step ap a b (ap u h))
    h

def body : Body 3 :=
  program Body.fork (.leaf (some (some none)))
    (.leaf (some none)) (.leaf none)

def stepBody : Body 3 :=
  step Body.fork (.leaf (some (some none))) (.leaf (some none)) (.leaf none)

theorem step_sub (a b k : T 1) :
    sub (cons k (cons b (cons a Empty.elim))) stepBody.term =
      step T.ap a b k := by
  rfl

def Act (k g : T 1) : Prop :=
  ∀ a b h, Conv (g ⬝ (g ⬝ k ⬝ a) ⬝ b ⬝ h) (program T.ap a b h)

theorem step_congr {a a' b b' k k' : T 1}
    (ha : Conv a a') (hb : Conv b b') (hk : Conv k k') :
    Conv (step T.ap a b k) (step T.ap a' b' k') := by
  let σ : V 3 → T 1 := cons k (cons b (cons a Empty.elim))
  let τ : V 3 → T 1 := cons k' (cons b' (cons a' Empty.elim))
  have e : ∀ i, Conv (σ i) (τ i) := by
    intro i
    cases i with
    | none => exact hk
    | some i =>
      cases i with
      | none => exact hb
      | some i =>
        cases i with
        | none => exact ha
        | some i => exact Empty.elim i
  simpa [σ, τ, step_sub] using (Force.body_ext stepBody e)

theorem power_congr {f g x : T 1} (h : Conv f g) :
    ∀ n, Conv (power T.ap f n x) (power T.ap g n x) := by
  intro n
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact .ap h ih

theorem h_self {k : T 1} (law : Erases k) :
    Conv (selector k 1 ⬝ selector k 1) k := by
  simpa [selector] using law k (selector k 1)

theorem h_two {k : T 1} (law : Erases k) :
    Conv (selector k 2 ⬝ selector k 2) (selector k 1) := by
  simpa [selector] using law (selector k 1) (selector k 2)

theorem h_three {k : T 1} (law : Erases k) :
    Conv (selector k 2 ⬝ selector k 2 ⬝ selector k 2) k := by
  have q : Conv (selector k 2 ⬝ selector k 2 ⬝ selector k 2)
      (selector k 1 ⬝ selector k 2) :=
    .ap (h_two law) (.refl _)
  exact q.trans (by simpa [selector] using law k (selector k 2))

theorem erase_three {k a d e h : T 1} (law : Erases k) :
    Conv ((power T.ap k 3 a) ⬝ d ⬝ e ⬝ h) a := by
  change Conv (k ⬝ (k ⬝ (k ⬝ a)) ⬝ d ⬝ e ⬝ h) a
  exact (app2 (law (k ⬝ (k ⬝ a)) d) e h).trans
    ((app1 (law (k ⬝ a) e) h).trans (law a h))

theorem erase_two {k b e h : T 1} (law : Erases k) :
    Conv ((power T.ap k 2 b) ⬝ e ⬝ h) b := by
  change Conv (k ⬝ (k ⬝ b) ⬝ e ⬝ h) b
  exact (app1 (law (k ⬝ b) e) h).trans (law b h)

theorem choice_eq_c5 (s a b c d e : T 1) :
    choice T.ap s a b c d e = TriadSelect.c5 s a b c d e := by
  rfl

theorem choice0 {k : T 1} (law : Erases k) (a b c d e : T 1) :
    Conv (choice T.ap (selector k 0) a b c d e) a := by
  rw [choice_eq_c5]
  simpa [selector] using (RankMachine.first_of_five law a b c d e)

theorem marker {k : T 1} (law : Erases k) :
    Conv (selector k 4 ⬝ selector k 4 ⬝ selector k 4 ⬝
      selector k 4 ⬝ selector k 4) k := by
  let h := selector k 4
  have q₁ : Conv (h ⬝ h) (selector k 3) := by
    simpa [h, selector] using law (selector k 3) h
  have q₂ : Conv (selector k 3 ⬝ h) (selector k 2) := by
    simpa [h, selector] using law (selector k 2) h
  have q₃ : Conv (selector k 2 ⬝ h) (selector k 1) := by
    simpa [h, selector] using law (selector k 1) h
  have q₄ : Conv (selector k 1 ⬝ h) k := by
    simpa [selector] using law k h
  exact (app3 q₁ h h h).trans
    ((app2 q₂ h h).trans ((app1 q₃ h).trans q₄))

theorem at_four {k a b : T 1} (law : Erases k) :
    Conv (program T.ap a b (selector k 4)) (step T.ap a b k) := by
  let h := selector k 4
  let hp := h ⬝ h ⬝ h ⬝ h ⬝ h
  have q : Conv (program T.ap a b h) (step T.ap a b hp) := by
    simpa only [h, program, apply6] using
      (sel4 law
        (power T.ap (a ⬝ a ⬝ a) 12 a)
        (power T.ap (h ⬝ h) 3 a)
        (power T.ap (h ⬝ h ⬝ h) 2 b)
        (h ⬝ h ⬝ h ⬝ h ⬝ b)
        (step T.ap a b hp) h)
  exact q.trans (step_congr (.refl _) (.refl _) (marker law))

theorem read1 {k : T 1} (law : Erases k) (a b : T 1) :
    Conv (program T.ap a b (selector k 1)) a := by
  let h := selector k 1
  let w := h ⬝ h
  let v := w ⬝ h
  let u := v ⬝ h
  let A := power T.ap (a ⬝ a ⬝ a) 12 a
  let B := power T.ap w 3 a
  let C := power T.ap v 2 b
  let D := u ⬝ b
  let E := step T.ap a b (u ⬝ h)
  dsimp [program]
  change Conv (h ⬝ A ⬝ B ⬝ C ⬝ D ⬝ E ⬝ h) a
  have q := app3 (sel1 law A B C) D E h
  have bb : Conv (B ⬝ D ⬝ E ⬝ h) a := by
    exact (app3 (power_congr (x := a) (h_self law) 3) D E h).trans
      (erase_three (a := a) (d := D) (e := E) (h := h) law)
  exact q.trans bb

theorem read2 {k : T 1} (law : Erases k) (a b : T 1) :
    Conv (program T.ap a b (selector k 2)) b := by
  let h := selector k 2
  let w := h ⬝ h
  let v := w ⬝ h
  let u := v ⬝ h
  let A := power T.ap (a ⬝ a ⬝ a) 12 a
  let B := power T.ap w 3 a
  let C := power T.ap v 2 b
  let D := u ⬝ b
  let E := step T.ap a b (u ⬝ h)
  dsimp [program]
  change Conv (h ⬝ A ⬝ B ⬝ C ⬝ D ⬝ E ⬝ h) b
  have q := app2 (sel2 law A B C D) E h
  have cc : Conv (C ⬝ E ⬝ h) b := by
    have hv : Conv v k := by
      have q₁ : Conv (h ⬝ h ⬝ h) (selector k 1 ⬝ h) :=
        .ap (h_two law) (.refl _)
      exact q₁.trans (by simpa [selector] using law k h)
    exact (app2 (power_congr (x := b) hv 2) E h).trans
      (erase_two (b := b) (e := E) (h := h) law)
  exact q.trans cc

end FrontierResearch.PackedMachine
