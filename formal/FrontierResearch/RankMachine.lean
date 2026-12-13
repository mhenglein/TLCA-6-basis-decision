import FrontierResearch.Triad

/-! A ternary rule acts as a pair on two selectors. A third selector
performs one step of either marked combinator. -/
namespace FrontierResearch.RankMachine
open T TriadHead Diagonal
open TriadSelect (c5 selector c5_read1 c5_read2 c5_read3 c5_read4 app1 app2 app3 app4)
open Force (Erases)

def choice {α} (ap : α → α → α) (s a b c d e : α) : α :=
  let w := ap s s
  let u := ap w s
  let v := ap u s
  let a' := ap s (ap s (ap s (ap s a)))
  let b' := ap w (ap w (ap w b))
  let c' := ap u (ap u c)
  ap (ap (ap (ap (ap (ap s a') b') c') (ap v d)) e) s

def tag {α} (ap : α → α → α) (k : α) : Nat → α
  | 0 => k
  | j+1 => ap k (tag ap k j)

def state {α} (ap : α → α → α) (k r : α) (j : Nat) (d : α) :=
  ap r (ap (ap r (tag ap k j)) d)

def step {α} (ap : α → α → α) (k t d b : α) :=
  let l := ap d (tag ap k 1)
  let r := ap d (tag ap k 2)
  let f := ap (ap l b) k
  let g := ap (ap r b) k
  choice ap t (state ap k d 1 b) d (state ap k d 3 (ap (ap d d) b))
    (state ap k l 4 (ap (ap l r) b)) (ap (ap f g) k)

def program {α} (ap : α → α → α) (a b h : α) :=
  let t := ap a (tag ap h 1)
  let d := ap a (tag ap h 2)
  choice ap h (step ap h t d b) a b a b

def body : Body 3 := program Body.fork (.leaf (some (some none)))
  (.leaf (some none)) (.leaf none)
def R : Rule := ⟨3,body⟩

abbrev fst (k p : T 1) := p ⬝ selector k 1
abbrev snd (k p : T 1) := p ⬝ selector k 2
abbrev start (k g : T 1) := state (@T.ap 1) k g
abbrev core (k a b : T 1) := step (@T.ap 1) k (fst k a) (snd k a) b

theorem first_of_five {k : T 1} (ek : Erases k) (a b c d e : T 1) :
    Conv (c5 k a b c d e) a := by
  let x := k ⬝ (k ⬝ (k ⬝ (k ⬝ a)))
  let y := (k ⬝ k) ⬝ ((k ⬝ k) ⬝ ((k ⬝ k) ⬝ b))
  let z := (k ⬝ k ⬝ k) ⬝ ((k ⬝ k ⬝ k) ⬝ c)
  let w := (k ⬝ k ⬝ k ⬝ k) ⬝ d
  refine (app4 (ek x y) z w e k).trans ?_
  refine (app3 (ek (k ⬝ (k ⬝ (k ⬝ a))) z) w e k).trans ?_
  refine (app2 (ek (k ⬝ (k ⬝ a)) w) e k).trans ?_
  exact (app1 (ek (k ⬝ a) e) k).trans (ek a k)

def args (a b : T 1) : V 2 → T 1 := cons b (cons a Empty.elim)

theorem expands (a b h : T 1) :
    sub (cons h (args a b)) body.term = c5 h (core h a b) a b a b := rfl

theorem left {k g : T 1} (law : Erases k) (act : Act body g) (a b : T 1) :
    Conv (fst k (g ⬝ a ⬝ b)) a := by
  refine (act (args a b) (selector k 1)).trans ?_
  rw [expands]
  exact c5_read1 law _ _ _ _ _

theorem right {k g : T 1} (law : Erases k) (act : Act body g) (a b : T 1) :
    Conv (snd k (g ⬝ a ⬝ b)) b := by
  refine (act (args a b) (selector k 2)).trans ?_
  rw [expands]
  exact c5_read2 law _ _ _ _ _

def stage : Body 4 := step Body.fork (.leaf Machine.j₁) (.leaf Machine.j₂)
  (.leaf Machine.j₃) (.leaf Machine.j₄)

theorem dispatch {k g : T 1} (law : Erases k) (act : Act body g) (i : Nat) (d b : T 1) :
    Conv (start k g i d ⬝ b ⬝ k) (step T.ap k (tag T.ap k i) d b) := by
  let t := tag T.ap k i
  let a := g ⬝ t ⬝ d
  refine (act (args a b) k).trans ?_
  rw [expands]
  refine (first_of_five law _ _ _ _ _).trans ?_
  change Conv (sub (Machine.four k (fst k a) (snd k a) b) stage.term)
    (sub (Machine.four k t d b) stage.term)
  apply Force.body_ext
  intro j
  match j with
  | none => exact .refl _
  | some none => exact right law act t d
  | some (some none) => exact left law act t d
  | some (some (some none)) => exact .refl _

theorem codeK {k g : T 1} (law : Erases k) (act : Act body g) (x y : T 1) :
    Conv (start k g 0 g ⬝ x ⬝ k ⬝ y ⬝ k) x := by
  have p : Conv (start k g 0 g ⬝ x ⬝ k) (start k g 1 x) :=
    (dispatch law act 0 g x).trans (first_of_five law _ _ _ _ _)
  exact (app2 p y k).trans ((dispatch law act 1 x y).trans (c5_read1 law _ _ _ _ _))

theorem stepS {k g : T 1} (law : Erases k) (act : Act body g) (f x : T 1) :
    Conv (start k g 3 (g ⬝ g ⬝ f) ⬝ x ⬝ k) (start k g 4 (g ⬝ f ⬝ x)) := by
  let l := fst k (g ⬝ g ⬝ f)
  let r := snd k (g ⬝ g ⬝ f)
  have p : Conv (start k g 3 (g ⬝ g ⬝ f) ⬝ x ⬝ k) (start k l 4 (l ⬝ r ⬝ x)) :=
    (dispatch law act 3 (g ⬝ g ⬝ f) x).trans (c5_read3 law _ _ _ _ _)
  have a := left law act g f
  have b := right law act g f
  exact p.trans (.ap a (.ap (.ap a (.refl _)) (.ap (.ap a b) (.refl _))))

theorem codeS {k g : T 1} (law : Erases k) (act : Act body g) (f u x : T 1) :
    Conv (start k g 2 g ⬝ f ⬝ k ⬝ u ⬝ k ⬝ x ⬝ k)
      (f ⬝ x ⬝ k ⬝ (u ⬝ x ⬝ k) ⬝ k) := by
  have p : Conv (start k g 2 g ⬝ f ⬝ k) (start k g 3 (g ⬝ g ⬝ f)) :=
    (dispatch law act 2 g f).trans (c5_read2 law _ _ _ _ _)
  have q := (app2 p u k).trans (stepS law act f u)
  let d := g ⬝ f ⬝ u
  have r : Conv (start k g 4 d ⬝ x ⬝ k)
      (fst k d ⬝ x ⬝ k ⬝ (snd k d ⬝ x ⬝ k) ⬝ k) :=
    (dispatch law act 4 d x).trans (c5_read4 law _ _ _ _ _)
  exact ((app2 q x k).trans r).trans (.ap (.ap (app2 (left law act f u) x k)
    (app2 (right law act f u) x k)) (.refl _))

theorem laws {k g : T 1} (law : Erases k) (act : Act body g) :
    Laws (start k g 0 g) (start k g 2 g) k :=
  ⟨codeK law act,codeS law act⟩

end FrontierResearch.RankMachine
