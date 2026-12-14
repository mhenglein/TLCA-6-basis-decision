import FrontierResearch.SingleInnerPrefix

/-! On [i]t, the final slot of t is the very same [i]t. Program the prefix to leave K in front of it. -/
namespace FrontierResearch.SingleInnerRelay
open T SingleWire SingleLength SingleList SingleInnerBase
open SingleShape (Block)
open SingleSeries (pad old_pad)
open SingleGrade (extra push)
variable {l : List Block} {x y a b : T 1} {i j : Nat}
open SingleInnerPrefix

def width (n : Nat) := 2*n-1+2
def entry (n i : Nat) : T 1 := pad (2*width n-i-2) k

variable {n : Nat}

theorem slots (l : List Block) (n : Nat) :
    ∃ a, Plan l (entry (n+2)) (n+2) a :=
  make (fun _ => old_pad _ (old_k _)) _

theorem pushes (h : Plan l (entry n) n a) (y : T 1) :
    Increases (box l a y) (width n) := by
  intro x
  exact before (extra (extra (SingleInnerPrefix.length h x) _) _) (openBox l _ _ _)

theorem twice (h : Plan l (entry n) n a) (y : T 1) (v : i<n) :
    Conv (box l a y ⬝ entry n i) (pad (width n-i-2) k) := by
  have r := pushes h y (entry n i)
  unfold entry at r ⊢
  rw [show 2*width n-i-2=width n+(width n-i-2) by unfold width;omega] at r ⊢
  exact remove (width n) _ r

theorem relay (h : Plan l (entry n) n a) (y : T 1) (v : i<n) :
    Conv (box l a y ⬝ pad i (box l a y)) (pad (i+1) (box l a y)) := by
  let t := box l a y
  let z := pad i t
  obtain ⟨s,m,hits,b⟩ := h.2 z
  obtain ⟨u,r,rfl,j⟩ := hits i v
  apply (openBox _ _ _ _).trans
  apply (push (push b _) _).trans
  rw [SingleList.append]
  have first : Conv (app z u ⬝ entry n i) (pad (width n-i-2) k) :=
    (push (erase t u j) _).trans (twice h y v)
  have c := extra (count (app z u ⬝ entry n i) r) (inner l y z)
  rw [List.length_append,List.length_cons] at m
  rw [show r.length+1=width n-i-2 by unfold width;omega] at c
  exact push (SingleTail.finish (SingleTail.shift first c)) z

end FrontierResearch.SingleInnerRelay
