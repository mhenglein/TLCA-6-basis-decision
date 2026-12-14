import FrontierResearch.SingleDeliver

/-! Two selectable occurrences of a payload in a self application.
Their separation depends on the length of the argument list, while
all the other supplied operands may change between the two programs. -/
namespace FrontierResearch.SingleDouble
open T SingleWire SingleLength SingleGrade
open SingleTail (Form shift finish)
open SingleSeries (pad old_pad)
open SingleShape (Block dot)
open SingleRetract (eval)
open SingleDeliver (Right send)

def length (i j : Nat) := i+j+3

/-- The first argument is a. There are i intervening arguments, a
payload with n arguments on y, and j+1 arguments after the payload. -/
def Tag (t a y : T 1) (i j n : Nat) :=
  ∀ z, ∃ u v, Added (z ⬝ a) i u ∧ Added y n v ∧ Added (u ⬝ v) (j+1) (t ⬝ z)

variable {t a y z u v : T 1} {i j n : Nat}

theorem rest (h : Tag t a y i j n) (z : T 1) :
    Added (z ⬝ a) (i+j+2) (t ⬝ z) := by
  obtain ⟨_,v,x,_,e⟩ := h z
  rw [show i+j+2 = i+1+(j+1) by omega]
  exact merge (extra x v) e

theorem count (h : Tag t a y i j n) : Increases t (length i j) := by
  intro z
  rw [length,show i+j+3 = 1+(i+j+2) by omega]
  exact merge (extra (.same (.refl _)) _) (rest h z)

theorem pick (e : Conv u k) (p : Added y n v) (a : Added (u ⬝ v) (j+1) z) :
    Added y (n+j) z := by
  obtain ⟨s,b⟩ := strip a
  exact merge p (shift ((push (push e v) s).trans (k_two _ _)) b)

theorem early (h : Tag t (pad (i+1) k) y i j n) :
    Added y (n+j+(i+j+2)) (t ⬝ t) := by
  obtain ⟨u,v,x,p,e⟩ := h (pad (i+1) k)
  have a := merge (extra (.same (.refl _)) _) x
  rw [Nat.add_comm 1] at a
  exact merge (pick (finish a) p e) (rest h t)

theorem late (h : Tag t (pad (length i j+i) k) y i j n) :
    Added y (n+j) (t ⬝ t) := by
  obtain ⟨u,v,x,p,e⟩ := h t
  exact pick (finish (merge (count h _) x)) p e

theorem travel (l : Nat) (s : Block) (h : s ≠ dot) :
    ∃ d, ∀ t : T 1, Increases t l → Added (t ⬝ t) d (eval t s) := by
  induction s with
  | leaf w => match w with
    | none => exact False.elim (h rfl)
  | fork a b x y =>
    cases a with
    | fork p q =>
      obtain ⟨d,e⟩ := x (by intro r; cases r)
      exact ⟨d+1,fun t v => extra (e t v) _⟩
    | leaf i =>
      match i with
      | none =>
        cases b with
        | leaf j => match j with
          | none => exact ⟨0,fun _ _ => .same (.refl _)⟩
        | fork p q =>
          obtain ⟨d,e⟩ := y (by intro r; cases r)
          exact ⟨d+l,fun t v => merge (e t v) (v _)⟩

variable {f : Form}

/-- Only the number of right steps to y is fixed. Each choice of
selector a can use a different expression. -/
def Mark (f : Form) (i j n r : Nat) :=
  ∀ a, Known f a → ∃ p, Right f r p ∧ ∀ y, Tag (p y) a y i j n

def Read (f : Form) (s : Block) (b : Nat) :=
  ∃ v, Known f v ∧ ∀ z, Added (eval z s) b (v ⬝ z)

theorem gap {s : Block} (high : High f) (mark : Mark f i j n r) (read : Read f s b) (h : s ≠ dot) :
    Per f (i+j+2) := by
  obtain ⟨d,e⟩ := travel (length i j) s h
  obtain ⟨v,o,w⟩ := read
  have test (N B : Nat)
      (h : ∀ t y : T 1, Tag t (pad N k) y i j n → Added y B (t ⬝ t)) :
      Per f (B+d+b+R f*r+R f) := by
    obtain ⟨p,c,t⟩ := mark _ (old_pad N (old_k _))
    obtain ⟨q,l,g⟩ := send c o
    apply expose high l
    intro y
    exact merge (merge (merge (h _ _ (t y)) (e _ (count (t y)))) (w _)) (g y)
  exact minus (test (i+1) (n+j+(i+j+2)) (fun _ _ => early))
    (test (length i j+i) (n+j) (fun _ _ => late)) (by omega)

end FrontierResearch.SingleDouble
