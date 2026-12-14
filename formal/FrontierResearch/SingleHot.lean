import FrontierResearch.SingleSeal

/-! A strong marked-head test with two arbitrary inputs. Preservation of this test propagates through all the letters after the first D. -/
namespace FrontierResearch.SingleHot
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord SingleYield
open SingleDiagonal (iter)
open SingleShape (Block dot)

def Strong (c : Row) (z p : Raw) := ∀ v w, Arrive c (p ⋄ v ⋄ w) z 2
def Preserves (c : Row) (z p : Raw) := ∀ x, Strong c z x → Strong c z (p ⋄ x)

def power : Nat → Word
  | 0 => .start
  | i+1 => .L (power i)

def HasD (w : Word) := ∀ i, w ≠ power i

theorem init (c : Row) (z : Raw) : Strong c z z :=
  fun x y => now z [x,y] (Nat.le_refl 2)

theorem begin (v : Strong c z p) (u : Path c q p) : Strong c z q :=
  fun x y => early (ap (ap u x) y) (v x y)

theorem stackHot (v : Strong c z p) (l : List Raw) (b : 2 ≤ l.length) :
    Arrive c (stack p l) z 2 := by
  match l with
  | [] | [_] => contradiction
  | x :: y :: r => exact lower (afterwards (v x y) r) (Nat.le_add_right _ _)

theorem right (v : Strong c z p) (x : Raw) : Strong c z (p ⋄ x) :=
  fun y w => stackHot v [x,y,w] (by simp)

theorem add (v : Strong c z p) (l : List Raw) : Strong c z (stack p l) := by
  induction l generalizing p with
  | nil => exact v
  | cons x _ ih => exact ih (right v x)

theorem used (v : Strong c z p) (w : Word) (x : Raw) : Strong c z (form p x w) := by
  obtain ⟨t,_,h⟩ := center w p x
  rw [h]
  exact add v _

theorem extend (v : Preserves c z p) (w : Word) (h : Strong c z x) :
    Strong c z (form p x w) := by
  induction w with
  | start => exact v _ h
  | L _ ih => exact v _ ih
  | D _ ih => exact right ih _

theorem forward (v : Preserves c z p) (h : Strong c z (p ⋄ x)) (w : Word) :
    Strong c z (form p x w) := by
  induction w with
  | start => exact h
  | L _ ih => exact v _ ih
  | D _ ih => exact right ih _

theorem pure (a x : Raw) (i : Nat) : form a x (power i) = iter a x (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => change a ⋄ form a x (power i) = _; rw [ih];rfl

theorem score (i : Nat) : SingleBalance.score (power i) = some (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [power,SingleBalance.score,ih];rfl

theorem hasD (a : SingleBare.Bad w) : HasD w := by
  rintro i rfl
  cases a _ (score i)

theorem firstD (p1 : Preserves c z p) (h : HasD w)
    (u : ∀ j, Strong c z (iter p x (j+1) ⋄ p)) : Strong c z (form p x w) := by
  suffices b : (∃ i, w = power i) ∨ Strong c z (form p x w) by
    rcases b with ⟨i,g⟩ | g
    · exact (h i g).elim
    · exact g
  clear h
  induction w with
  | start => exact .inl ⟨0,rfl⟩
  | L _ ih =>
    rcases ih with ⟨i,rfl⟩|g
    · exact .inl ⟨i+1,rfl⟩
    · exact .inr (p1 _ g)
  | D _ ih =>
    right
    rcases ih with ⟨i,rfl⟩|g
    · change Strong c z (form p x (power i) ⋄ p)
      rw [pure]
      exact u _
    · exact right g _

theorem bare (v : Strong c X p) (a : ∃ j, Partial j ∧ Path c p j) : SingleBare.Dead c p := by
  intro t h
  match t with
  | [] =>
    obtain ⟨j,g,r⟩ := a
    exact SingleBare.noEmpty g (SingleVisible.switch (l := []) (SingleVisible.eqn r) h)
  | [x] =>
    have f := ap h F
    obtain ⟨l,q,m⟩ := v x F
    have u := SingleArity.agree m f (remains _ rfl) rfl
    have i := congrArg SingleArity.arity u
    rw [SingleArity.shape] at i
    change SingleArity.arity X + l.length = SingleArity.arity X+1 at i
    omega
  | x :: y :: l =>
    exact noBare (lower (afterwards (v x y) l) (by omega)) h

end FrontierResearch.SingleHot
