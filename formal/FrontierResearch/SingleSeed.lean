import FrontierResearch.SingleHeat

/-! With one leading copy the action U B U v exposes the middle word on B,v. Induct on the templates built by the two operations U B and U B U. -/
namespace FrontierResearch.SingleSeed
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord SingleHot SingleYield
open SingleShape (Block dot)
open SingleDiagonal (iter)

variable {ts : List Block} {w : Word} {a p z b : Raw}
local notation "C" => rule [dot] w ts

inductive Gens (a b : Raw) : Raw → Prop
  | base : Gens a b b
  | up {p : Raw} : Gens a b p → Gens a b (a ⋄ p)
  | pair {p : Raw} : Gens a b p → Gens a b (a ⋄ p ⋄ a)

theorem plus (h : Gens a b p) (u : Gens a p x) : Gens a b x := by
  induction u with
  | base => exact h
  | up _ ih => exact .up ih
  | pair _ ih => exact .pair ih

theorem call (q : Path C a .u) (x y v : Raw) :
    Path C (a ⋄ x ⋄ y ⋄ v) (stack (y ⋄ x ⋄ form x v w ⋄ x) (fill x ts)) :=
  SingleArity.trans (ap (ap (ap q x) y) v) (.more ((net [dot] w ts).move x y v) .done)

theorem applied (q : Path C a .u) (h : Strong C z (v ⋄ p)) : Strong C z (a ⋄ p ⋄ v) := by
  intro y t
  refine early (ap (call q p v y) t) ?_
  have e := stackHot h (form p y w :: p :: (fill p ts ++ [t])) (by simp)
  rw [stack,stack,stack_append] at e
  exact e

theorem via (q : Path C a .u) (h : Strong C z (form p x w)) : Strong C z (a ⋄ p ⋄ a ⋄ x) := by
  have u := SingleHot.begin (add (right (right (right h p) _) _) _) (call q p (form p x w) p)
  exact SingleHot.begin (add u _) (call q p a x)

theorem preserves (q : Path C a .u) (h : Gens a b p) (u : Preserves C z b) :
    Preserves C z p := by
  induction h with
  | base => exact u
  | up _ _ => exact fun _ g => applied q (right g _)
  | pair _ ih => exact fun _ g => via q (extend ih _ g)

theorem swap (q : Path C a .u) (v : Preserves C z p)
    (e : ∀ x, Gens a p x → Strong C z (p ⋄ x)) (h : Gens a (a ⋄ p) y) :
    Strong C z (y ⋄ p) := by
  induction h with
  | base => exact applied q (e _ .base)
  | up g _ => exact applied q (e _ (plus (.up .base) g))
  | pair g ih => exact via q (forward (preserves q (plus (.up .base) g) v) ih _)

theorem products (q : Path C a .u) (r : Strong C z b) (h : Gens a b p)
    (y : Raw) (g : Gens a p y) : Strong C z (p ⋄ y) := by
  have v : Preserves C z b := fun _ _ => right r _
  induction h generalizing y with
  | base => exact right r _
  | up j ih => exact applied q (swap q (preserves q j v) ih g)
  | pair j ih => exact via q (forward (preserves q j v) (ih _ (plus (.pair .base) g)) _)

theorem iterated (q : Path C a .u) (r : Strong C z b) (h : Gens a b p)
    (j : Nat) (x : Raw) (g : Gens a p x) : Strong C z (iter (a ⋄ p) a (j+1) ⋄ x) := by
  induction j generalizing x with
  | zero => exact via q (forward (preserves q h (fun _ _ => right r _)) (products q r h x g) _)
  | succ j ih =>
    exact SingleHot.begin (add (right (right (ih p .base) _) _) _)
      (call q p (iter (a ⋄ p) a (j+1)) x)

theorem word (q : Path C a .u) (r : Strong C z b) (d : HasD w) (h : Gens a b p) :
    Strong C z (form p a w) := by
  have v := preserves q h (z := z) (fun _ _ => right r _)
  induction h with
  | base => exact used r _ _
  | up h _ => exact firstD v d (fun j => iterated q r h j _ (.up .base))
  | pair h ih => exact forward v (via q (ih (preserves q h (fun _ _ => right r _)))) _

def Seed (w : Word) (ts : List Block) (a z p : Raw) :=
  ∃ b, Strong (rule [dot] w ts) z b ∧ Gens a b p

def Holds (w : Word) (ts : List Block) (a z p : Raw) :=
  Seed w ts a z p ∧ Seed w ts a z (p ⋄ a) ∧ Strong (rule [dot] w ts) z (p ⋄ a ⋄ a)

theorem block (q : Path C a .u) (d : HasD w) (v : Seed w ts a z p) :
    Holds w ts a z (a ⋄ p) := by
  obtain ⟨b,r,h⟩ := v
  exact ⟨⟨b,r,.up h⟩,⟨b,r,.pair h⟩,via q (word q r d h)⟩

theorem holds (q : Path C a .u) (g : HasD w) (z : Raw) (d : Word) :
    Holds w ts a z (form a z d) := by
  induction d with
  | start => exact block q g ⟨z,init _ _,.base⟩
  | L d ih => exact block q g ih.1
  | D d ih => exact ⟨ih.2.1,⟨_,ih.2.2,.base⟩,right ih.2.2 _⟩

end FrontierResearch.SingleSeed
