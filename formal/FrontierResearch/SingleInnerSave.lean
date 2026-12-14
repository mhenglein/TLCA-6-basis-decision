import FrontierResearch.SingleInnerBase

/-! Reuse after paying for the remaining inner operands. Every round adds at least one wrapper. -/
namespace FrontierResearch.SingleInnerSave
open T SingleWire SingleLength SingleList SingleInnerBase
open SingleShape (Block)
open SingleRetract (eval)
open SingleSeries (pad)
open SingleGrade (extra arg)
variable {l f g : List Block} {q : Block} {x y a b p : T 1} {i j d : Nat}

/-- One stored element comes back with d+2 wrappers at an old receiver. -/
structure Return (l : List Block) (a b : T 1) (d : Nat) : Prop where
  first : Known l a
  second : Known l b
  reads : ∀ y, Conv (b ⬝ box l a y) (pad (d+2) (box l a y))

def Holds (l : List Block) (a : T 1) (i : Nat) (p : T 1) :=
  Known l p ∧ ∀ x, Conv (p ⬝ x) (box l a (pad i x))

def send (l : List Block) (p : T 1) : Nat → T 1
  | 0 => p
  | n+1 => W l k (send l p n)

theorem oldSend (o : Known l p) (n : Nat) : Known l (send l p n) := by
  induction n with
  | zero => exact o
  | succ n ih => exact known (old_k _) ih

theorem supply (l : List Block) (p x : T 1) (n : Nat) :
    Added (p ⬝ pad n x) n (send l p n ⬝ x) := by
  induction n generalizing x with
  | zero => exact .same (.refl _)
  | succ n ih =>
    rw [show pad (n+1) x = pad n (k ⬝ x) from pad_add n 1 x]
    exact .push (ih _) (fire l _ _ _)

theorem seed (v : Return l a b d) :
    Holds l a d (send l (W l (U l) (W l (w l a) b)) d) := by
  refine ⟨oldSend (known (old_u _) (known (oldw v.first) v.second)) _,fun x => ?_⟩
  let y := pad d x
  have r : Added (pad (d+2) (box l a y)) 2 (W l (U l) (W l (w l a) b) ⬝ y) :=
    .push (.push (.same (v.reads y)) (fire _ _ _ _)) (fire _ _ _ _)
  have u := merge r (supply l _ x d)
  rw [Nat.add_comm 2 d] at u
  exact SingleTail.finish u

theorem again (v : Return l a b d) (s : Holds l a i p) :
    Holds l a (i+(d+1)) (send l (W l p b) (d+1)) := by
  refine ⟨oldSend (known s.1 v.second) _,fun x => ?_⟩
  let z := pad (d+1) x
  have m := (arg b (s.2 z)).trans (v.reads _)
  have u := merge (extra (.same m) z)
    (SingleTail.shift (fire l p b z) (supply l (W l p b) x (d+1)))
  rw [show 0+1+(d+1)=d+2 by omega] at u
  rw [pad_add]
  exact SingleTail.finish u

theorem many (v : Return l a b d) (n : Nat) :
    ∃ i p, n ≤ i ∧ Holds l a i p := by
  induction n with
  | zero => exact ⟨_,_,Nat.zero_le _,seed v⟩
  | succ n ih =>
    obtain ⟨i,p,g,h⟩ := ih
    exact ⟨i+(d+1),_,by omega,again v h⟩

/-- Allows an appender which needs to see one further argument.
This suffices because the decoder always supplies that argument. -/
def Puts (a : T 1) (j : Nat) :=
  ∀ x z, ∃ u, Added x j u ∧ Conv (a ⬝ x ⬝ z) (u ⬝ z)

theorem puts (h : Increases a j) : Puts a j := fun x _ => ⟨_,h x,.refl _⟩

def Stored (l : List Block) (q : Block) (h : Nat) : Prop :=
  ∃ a j, Known l a ∧ Puts a j ∧
    ∀ y, Conv (eval (box l a y) q) (pad h (box l a y))

theorem useSlot (v : Stored (f++q::g) q (g.length+(d+2))) :
    ∃ a b j, Puts a j ∧ Return (f++q::g) a b d := by
  obtain ⟨a,j,o,h,w⟩ := v
  refine ⟨a,_,j,h,o,oldGate (f++q::g) f.length,fun y => ?_⟩
  exact remove g.length (d+2) (SingleTail.shift (w _) (select f g q _))

end FrontierResearch.SingleInnerSave
