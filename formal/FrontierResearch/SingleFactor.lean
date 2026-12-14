import FrontierResearch.SingleParity

/-! The left factors in a right-nested block may differ. Following
the first operand of each head exposes an exact number of arguments. -/
namespace FrontierResearch.SingleFactor
open T SingleWire SingleLength SingleRear SingleLeaf
open SingleShape (Block dot)
open SingleRetract (eval)
open SingleSeries (pad old_pad)

def weight : Block → Nat
  | .leaf _ => 4
  | .fork (.leaf _) q => weight q + 5
  | .fork (.fork a b) _ => weight (.fork a b) + 1

/-- A factor always has at least two leaves. Its weight is prescribed. -/
inductive Chain (w : Nat) : Nat → Block → Prop
  | nil : Chain w 0 dot
  | cons {a b t h} : weight (.fork a b) = w → Chain w h t →
      Chain w (h+1) (.fork (.fork a b) t)

theorem parity (s : Block) : chosen (decide (weight s % 2 = 1)) s := by
  induction s with
  | leaf => rw [weight,chosen]; decide
  | fork a b x y =>
    rw [chosen,Bool.or_eq_true]
    cases a with
    | leaf =>
      right
      rw [weight,show (!(decide ((weight b + 5) % 2 = 1))) =
        decide (weight b % 2 = 1) by apply Bool.eq_iff_iff.mpr; simp; constructor <;> intro <;> omega]
      exact y
    | fork p q =>
      left
      rw [weight,show (!(decide ((weight (.fork p q) + 1) % 2 = 1))) =
        decide (weight (.fork p q) % 2 = 1) by apply Bool.eq_iff_iff.mpr; simp; constructor <;> intro <;> omega]
      exact x

theorem mixed (c : Chain w (h+2) r) : chosen true r := by
  cases c with
  | @cons a b t _ e c =>
    cases c with
    | @cons p q z _ f _ =>
      have x := parity (.fork a b)
      have y := parity (.fork p q)
      rw [e] at x
      rw [f] at y
      rw [chosen,Bool.or_eq_true]
      cases m : decide (w % 2 = 1) <;> rw [m] at x y
      · exact .inl x
      · right; rw [chosen,Bool.or_eq_true]; exact .inl y

def A (w : Nat) : T 1 := pad w k
def L (r : Block) (w : Nat) := box r (A w) k
def store (r : Block) (w : Nat) (y : T 1) := W r (L r w) (U r ⬝ y)

theorem open_store (r : Block) (w : Nat) (y z : T 1) :
    Conv (store r w y ⬝ z)
      (z ⬝ A w ⬝ eval k r ⬝ eval (eval z r) r ⬝ (y ⬝ eval z r) ⬝ eval (eval z r) r) :=
  (act r (L r w) _ z).trans ((act _ _ _ _).trans
    (push (push (unbox _ _ _ _) _) _))

theorem five (r : Block) (w : Nat) (y z : T 1) :
    Added (z ⬝ A w) 4 (store r w y ⬝ z) :=
  before (extra (extra (extra (extra (.same (.refl _)) _) _) _) _) (open_store r w y z)

variable {r : Block} {w : Nat} {y : T 1}

theorem reach (s : Block) : Added (A w) (weight s+1) (eval (store r w y) s ⬝ A w) ∧
    (∀ a b, s = .fork a b → Added (A w) (weight s) (eval (store r w y) s)) := by
  induction s with
  | leaf =>
    refine ⟨?_,fun _ _ e => nomatch e⟩
    rw [weight]
    exact merge (i := 1) (j := 4) (extra (.same (.refl _)) _) (five _ _ _ _)
  | fork a b x z =>
    suffices h : Added (A w) (weight (.fork a b)) (eval (store r w y) (.fork a b)) from
      ⟨extra h _,fun _ _ _ => h⟩
    cases a with
    | leaf =>
      rw [weight,show weight b + 5 = weight b + 1 + 4 by omega]
      exact merge z.1 (five _ _ _ _)
    | fork p q => exact extra (x.2 p q rfl) _

theorem read (c : Chain w h t) : Conv (eval (store r w y) t) (pad h (store r w y)) := by
  induction c with
  | nil => exact .refl _
  | @cons a b _ _ e _ ih =>
    have g := (reach (r := r) (w := w) (y := y) (.fork a b)).2 a b rfl
    rw [e] at g
    exact .ap (remove w 0 g) ih

end FrontierResearch.SingleFactor
