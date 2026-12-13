import FrontierResearch.HaltCost
import FrontierResearch.Turing

/-! The directed part of the existing SK compilation. Every configuration
starts by contracting an S at the head. A symmetric equation alone would
give no information about divergent computations. -/
namespace FrontierResearch.HaltRun
open Diagonal Bracket Bracket.E Turing

inductive Red : CL → CL → Prop
  | refl (m : CL) : Red m m
  | trans {m n p : CL} : Red m n → Red n p → Red m p
  | ap {f f' a a' : CL} : Red f f' → Red a a' →
      Red (CL.ap f a) (CL.ap f' a')
  | k_rule (x y : CL) : Red (CL.ap (CL.ap .k x) y) x
  | s_rule (f g x : CL) :
      Red (CL.ap (CL.ap (CL.ap .s f) g) x)
        (CL.ap (CL.ap f x) (CL.ap g x))

theorem Red.app_right {f f' : CL} (h : Red f f') (a : CL) :
    Red (CL.ap f a) (CL.ap f' a) :=
  .ap h (.refl _)

theorem Red.app2 {f f' : CL} (h : Red f f') (a b : CL) :
    Red (CL.ap (CL.ap f a) b) (CL.ap (CL.ap f' a) b) :=
  .ap (.ap h (.refl _)) (.refl _)

theorem Red.app3 {f f' : CL} (h : Red f f') (a b c : CL) :
    Red (CL.ap (CL.ap (CL.ap f a) b) c)
      (CL.ap (CL.ap (CL.ap f' a) b) c) :=
  .ap (.ap (.ap h (.refl _)) (.refl _)) (.refl _)

theorem cl_i (x : CL) : Red (CL.ap clI x) x := by
  exact Red.trans (Red.s_rule .k .k x) (Red.k_rule x (.ap .k x))

theorem beta (ρ : Fin n → CL) (t : E (n+1)) (x : CL) :
    Red (run ρ (cut t) ⋄ x) (run (push x ρ) t) := by
  induction t with
  | v i =>
    cases i using Fin.cases with
    | zero => exact cl_i x
    | succ j => exact Red.k_rule (ρ j) x
  | lit t => exact Red.k_rule t x
  | ap a b ha hb =>
    exact (Red.s_rule (run ρ (cut a)) (run ρ (cut b)) x).trans (.ap ha hb)

theorem beta1 (t : E 1) (x : CL) :
    Red (Bracket.close (cut t) ⋄ x) (run (push x empty) t) :=
  beta empty t x

theorem beta2 (t : E 2) (x y : CL) :
    Red (Bracket.close (cut (cut t)) ⋄ x ⋄ y) (run (push y (push x empty)) t) :=
  ((beta1 (cut t) x).app_right y).trans (beta _ t y)

theorem beta3 (t : E 3) (x y z : CL) :
    Red (Bracket.close (cut (cut (cut t))) ⋄ x ⋄ y ⋄ z) (run (push z (push y (push x empty))) t) :=
  ((beta2 (cut t) x y).app_right z).trans (beta _ t z)

theorem beta4 (t : E 4) (x y z u : CL) :
    Red (Bracket.close (cut (cut (cut (cut t)))) ⋄ x ⋄ y ⋄ z ⋄ u)
      (run (push u (push z (push y (push x empty)))) t) :=
  ((beta3 (cut t) x y z).app_right u).trans (beta _ t u)

theorem beta5 (t : E 5) (x y z u w : CL) :
    Red (Bracket.close (cut (cut (cut (cut (cut t))))) ⋄ x ⋄ y ⋄ z ⋄ u ⋄ w)
      (run (push w (push u (push z (push y (push x empty))))) t) :=
  ((beta4 (cut t) x y z u).app_right w).trans (beta _ t w)

theorem fetch (f : V n → CL) (i : V n) : Red (table f ⋄ tag i) (f i) := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    let rest := fun j : V n => f (some j)
    have p : Red (table f ⋄ tag i) (tag i ⋄ f none ⋄ table rest) :=
      beta1 (v 0 ⊚ lit (f none) ⊚ lit (table rest)) (tag i)
    cases i with
    | none => exact p.trans (Red.k_rule _ _)
    | some j =>
      have q : Red (tag (n := n+1) (some j) ⋄ f none ⋄ table rest)
          (table rest ⋄ tag j) := beta3 (v 0 ⊚ v 2) (tag j) (f none) (table rest)
      exact p.trans (q.trans (ih rest j))

theorem take_cell (b : V a) (xs : List (V a)) (h : CL) :
    Red (stack xs ⋄ (h ⋄ tag b ⋄ .k) ⋄ h) (h ⋄ tag (top b xs) ⋄ stack xs.tail) := by
  cases xs with
  | nil => exact Red.k_rule _ _
  | cons x xs => exact beta4 (v 0 ⊚ v 3 ⊚ v 2) (tag x) (stack xs) (h ⋄ tag b ⋄ .k) h

theorem move_left (b : V a) (q : V n) (w : V a) (f : CL) (l r : List (V a)) :
    Red (instr b (.left q w) ⋄ f ⋄ stack l ⋄ stack r)
      (f ⋄ tag q ⋄ stack l.tail ⋄ stack (top b l :: w :: r)) := by
  let h := fn4 (goLeft q w) ⋄ f ⋄ stack r
  have p : Red (instr b (.left q w) ⋄ f ⋄ stack l ⋄ stack r)
      (stack l ⋄ (h ⋄ tag b ⋄ .k) ⋄ h) :=
    beta3 (pop b (v 1) (lit (fn4 (goLeft q w)) ⊚ v 2 ⊚ v 0)) f (stack l) (stack r)
  exact (p.trans (take_cell b l h)).trans
    (beta4 (goLeft q w) f (stack r) (tag (top b l)) (stack l.tail))

theorem lookup (M : TM n a) (q : V n) (x : V a) :
    Red (control M ⋄ tag q ⋄ tag x) (instr M.blank (M.step q x)) :=
  ((fetch (fun j => table (fun y => instr M.blank (M.step j y))) q).app_right
    (tag x)).trans (fetch (fun y => instr M.blank (M.step q y)) x)

/-- A head S step with any number of extra arguments, followed by
further reductions in arbitrary positions. -/
inductive Begin : CL → CL → Prop
  | s (f g x : CL) : Begin (.s ⋄ f ⋄ g ⋄ x) (f ⋄ x ⋄ (g ⋄ x))
  | left {f g} : Begin f g → (x : CL) → Begin (f ⋄ x) (g ⋄ x)
  | thenR {a b c} : Begin a b → Red b c → Begin a c

theorem open_loop (f : CL) : Begin (fix f) (f ⋄ fix f) := by
  have q : Begin (fix f) (.k ⋄ f ⋄ half f ⋄ (.s ⋄ clI ⋄ clI ⋄ half f)) :=
    .s _ _ _
  exact q.thenR (.ap (.k_rule _ _) ((Red.s_rule _ _ _).trans (.ap (cl_i _) (cl_i _))))

theorem execute (M : TM n a) (q : V n) (l r : List (V a)) :
    Begin (loop M ⋄ tag q ⋄ stack l ⋄ stack r)
      (instr M.blank (M.step q (top M.blank r)) ⋄ loop M ⋄ stack l ⋄ stack r.tail) := by
  let h := fn5 (branch M) ⋄ loop M ⋄ tag q ⋄ stack l
  let x := tag (top M.blank r)
  let tail := stack r.tail
  have p : Begin (loop M ⋄ tag q ⋄ stack l ⋄ stack r)
      (stack r ⋄ (h ⋄ tag M.blank ⋄ .k) ⋄ h) :=
    ((((open_loop (fn4 (action M))).left _).left _).left _).thenR
      (beta4 (action M) (loop M) (tag q) (stack l) (stack r))
  have e : Red (h ⋄ x ⋄ tail) (control M ⋄ tag q ⋄ x ⋄ loop M ⋄ stack l ⋄ tail) :=
    beta5 (branch M) (loop M) (tag q) (stack l) x tail
  exact ((p.thenR (take_cell M.blank r h)).thenR e).thenR
    ((lookup M q (top M.blank r)).app3 _ _ _)

def config (M : TM n a) (q : V n) (l r : List (V a)) :=
  loop M ⋄ tag q ⋄ stack l ⋄ stack r

theorem transition (M : TM n a) (q : V n) (l r : List (V a)) :
    match M.step q (top M.blank r) with
    | .halt b => Begin (config M q l r) (result b)
    | .right q' w => Begin (config M q l r) (config M q' (w :: l) r.tail)
    | .left q' w => Begin (config M q l r)
        (config M q' l.tail (top M.blank l :: w :: r.tail)) := by
  have h := execute M q l r
  cases e : M.step q (top M.blank r) with
  | halt b =>
    rw [e] at h
    exact h.thenR (beta3 (lit (result b)) (loop M) (stack l) (stack r.tail))
  | right q' w =>
    rw [e] at h
    exact h.thenR (beta3 (goRight q' w) (loop M) (stack l) (stack r.tail))
  | left q' w =>
    rw [e] at h
    exact h.thenR (move_left M.blank q' w (loop M) l r.tail)

end FrontierResearch.HaltRun
