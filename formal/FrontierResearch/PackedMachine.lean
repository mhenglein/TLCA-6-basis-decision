import FrontierResearch.RankMachine

/-! One tag selects a state. A different tag marks application and
exposes the computation slot at the head of the evaluator. -/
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

def command {α} (ap : α → α → α) (k t d b : α) : α :=
  let l := tag ap k 1
  let r := tag ap k 2
  let m := tag ap k 4
  let f := ap d l
  let g := ap d r
  choice ap t
    (stage ap d k 1 b)
    d
    (stage ap d k 3 (ap (twice ap d k d) b))
    (stage ap f k 4 (ap (twice ap f k g) b))
    (ap (ap (ap (ap f b) m) (ap (ap g b) m)) m)

def step {α} (ap : α → α → α) (a b k : α) : α :=
  command ap k (ap a (tag ap k 1)) (ap a (tag ap k 2)) b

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

abbrev pair (k g a b : T 1) := twice T.ap g k a ⬝ b
abbrev start (k g : T 1) := state T.ap k g
abbrev mark (k : T 1) := tag T.ap k 4
abbrev fst (k a : T 1) := a ⬝ tag T.ap k 1
abbrev snd (k a : T 1) := a ⬝ tag T.ap k 2

theorem first {k g : T 1} (law : Erases k) (act : Act k g) (a b : T 1) :
    Conv (fst k (pair k g a b)) a :=
  (act a b (selector k 1)).trans (read1 law a b)

theorem second {k g : T 1} (law : Erases k) (act : Act k g) (a b : T 1) :
    Conv (snd k (pair k g a b)) b :=
  (act a b (selector k 2)).trans (read2 law a b)

def commandBody : Body 4 := command Body.fork (.leaf Machine.j₁) (.leaf Machine.j₂)
  (.leaf Machine.j₃) (.leaf Machine.j₄)

theorem dispatch {k g : T 1} (law : Erases k) (act : Act k g) (i : Nat) (d b : T 1) :
    Conv (start k g i d ⬝ b ⬝ mark k) (command T.ap k (tag T.ap k i) d b) := by
  let t := tag T.ap k i
  let a := pair k g t d
  refine (act a b (mark k)).trans ((at_four law).trans ?_)
  change Conv (sub (Machine.four k (fst k a) (snd k a) b) commandBody.term)
    (sub (Machine.four k t d b) commandBody.term)
  apply Force.body_ext
  intro j
  match j with
  | none | some (some (some none)) => exact .refl _
  | some none => exact second law act t d
  | some (some none) => exact first law act t d

theorem twice_congr {k g r a b : T 1} (p : Conv g r) (q : Conv a b) :
    Conv (twice T.ap g k a) (twice T.ap r k b) :=
  .ap p (.ap (.ap p (.refl _)) q)

theorem start_congr {k g r a b : T 1} (i : Nat) (p : Conv g r) (q : Conv a b) :
    Conv (start k g i a) (start k r i b) :=
  twice_congr p (.ap (twice_congr p (.refl _)) q)

theorem codeK {k g : T 1} (law : Erases k) (act : Act k g) (x y : T 1) :
    Conv (start k g 0 g ⬝ x ⬝ mark k ⬝ y ⬝ mark k) x := by
  have p : Conv (start k g 0 g ⬝ x ⬝ mark k) (start k g 1 x) :=
    (dispatch law act 0 g x).trans (choice0 law _ _ _ _ _)
  exact (app2 p y _).trans ((dispatch law act 1 x y).trans (TriadSelect.c5_read1 law _ _ _ _ _))

theorem stepS {k g : T 1} (law : Erases k) (act : Act k g) (f x : T 1) :
    Conv (start k g 3 (pair k g g f) ⬝ x ⬝ mark k)
      (start k g 4 (pair k g f x)) := by
  let l := fst k (pair k g g f)
  let r := snd k (pair k g g f)
  have p : Conv (start k g 3 (pair k g g f) ⬝ x ⬝ mark k)
      (start k l 4 (pair k l r x)) :=
    (dispatch law act 3 _ x).trans (TriadSelect.c5_read3 law _ _ _ _ _)
  have a := first law act g f
  exact p.trans (start_congr 4 a (.ap (twice_congr a (second law act g f)) (.refl _)))

theorem codeS {k g : T 1} (law : Erases k) (act : Act k g) (f b x : T 1) :
    Conv (start k g 2 g ⬝ f ⬝ mark k ⬝ b ⬝ mark k ⬝ x ⬝ mark k)
      (f ⬝ x ⬝ mark k ⬝ (b ⬝ x ⬝ mark k) ⬝ mark k) := by
  let m := mark k
  have p : Conv (start k g 2 g ⬝ f ⬝ m) (start k g 3 (pair k g g f)) :=
    (dispatch law act 2 g f).trans (TriadSelect.c5_read2 law _ _ _ _ _)
  have q := (app2 p b m).trans (stepS law act f b)
  let d := pair k g f b
  have r : Conv (start k g 4 d ⬝ x ⬝ m)
      (fst k d ⬝ x ⬝ m ⬝ (snd k d ⬝ x ⬝ m) ⬝ m) :=
    (dispatch law act 4 d x).trans (TriadSelect.c5_read4 law _ _ _ _ _)
  exact ((app2 q x m).trans r).trans (.ap (.ap (app2 (first law act f b) x m)
    (app2 (second law act f b) x m)) (.refl _))

theorem laws {k g : T 1} (law : Erases k) (act : Act k g) :
    Laws (start k g 0 g) (start k g 2 g) (mark k) :=
  ⟨codeK law act,codeS law act⟩

end FrontierResearch.PackedMachine
