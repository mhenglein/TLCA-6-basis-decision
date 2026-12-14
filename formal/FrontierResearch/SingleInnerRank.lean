import FrontierResearch.SingleInnerRelay

/-! Every subtree evaluates exactly to the marker with its computed number of K wrappers. -/
namespace FrontierResearch.SingleInnerRank
open T SingleWire SingleLength SingleList SingleInnerBase
open SingleShape (Block)
open SingleRetract (eval)
open SingleSeries (pad)
open SingleGrade (push)
open LastBlock (basis)
variable {l f g : List Block} {q : Block} {y a b : T 1} {i : Nat}
open SingleLeaf (size)
open SingleInnerPrefix (Plan)
open SingleInnerRelay (entry relay)
open SingleInnerSave (Stored)
open SingleInnerDecode (Mixed)
open SinglePath (aligned)
open LastBlock (last)

/-- Evaluation with the marker returning one more K on a padded copy of itself. -/
def rank : Block → Nat
  | .leaf _ => 0
  | .fork s t => match rank s with
    | 0 => rank t + 1
    | i+1 => i

theorem limit (q : Block) : rank q < size q := by
  induction q with
  | leaf => exact Nat.zero_lt_one
  | fork s t u v =>
    rw [SingleLeaf.size,rank]
    split <;> omega

theorem homogeneous (q : Block) (i : Bool) (e : aligned i (last q)) :
    rank q = if i then 0 else 1 := by
  induction q generalizing i with
  | leaf => rw [last,aligned] at e;subst i;rfl
  | fork s t u v =>
    rw [last,aligned,Bool.and_eq_true] at e
    rw [rank,u _ e.1,v _ e.2]
    cases i <;> rfl

theorem mixed (h : 2 ≤ rank q) : Mixed q := by
  intro i
  apply Bool.eq_false_iff.mpr
  intro e
  rw [homogeneous q i e] at h
  cases i <;> contradiction

theorem computes (h : Plan l (entry n) n a) (y : T 1) (q : Block) (b : size q ≤ n) :
    Conv (eval (box l a y) q) (pad (rank q) (box l a y)) := by
  induction q with
  | leaf => exact .refl _
  | fork s t u v =>
    rw [SingleLeaf.size] at b
    have e := u (by omega)
    rw [eval,rank]
    cases f : rank s with
    | zero =>
      rw [f] at e
      have i := limit t
      exact (Conv.ap e (v (by omega))).trans (relay h y (by omega))
    | succ i =>
      rw [f] at e
      exact (push e _).trans (k_two _ _)

theorem stored (l : List Block) (q : Block) : Stored l q (rank q) := by
  obtain ⟨a,s⟩ := SingleInnerRelay.slots l (size q)
  exact ⟨a,_,s.1,SingleInnerSave.puts (SingleInnerPrefix.length s),fun y => computes s y q (Nat.le_add_right _ _)⟩

theorem complete (f g : List Block) (h : g.length+2 ≤ rank q) :
    Complete (basis (rule (f++q::g))) :=
  SingleInnerDecode.complete (stored _ q) h (mixed (Nat.le_trans (Nat.le_add_left _ _) h))

end FrontierResearch.SingleInnerRank
