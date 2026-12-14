import FrontierResearch.SingleZeroGate

/-! Surround the fixed program by an initial appender and arbitrarily many K stages. All controls are absorbed except for the last appender group, which pays a fixed exit cost. -/
namespace FrontierResearch.SingleZeroAction
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordList (Good runW)
open SingleBlankBase (Layers)
open SingleLength (Added merge before)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleZeroFlow (Can)
variable {v : Layers}
open SingleZeroSelector (copiesReset reset)
open SingleZeroPeel (state)
open SingleZeroFrame (Frame)
variable {b : Frame s}
open SingleZeroResponse (Sends)
open SingleZeroReturn (returns)
open SingleZeroExit (Gate debt)
open SingleZeroGate (costG countG hit)

def Ready (b : Frame s) := ∃ A, Can s A ∧ ∀ x, Sends b x (A x)

theorem surround (u : Ready b) (d : Gate b) (i : Nat) :
    ∃ p, Good s p ∧ ∀ x, Added (pad ((b.d.d+1)*i) (spell d.g x s.w)) (debt b+s.r) (p ⬝ x) := by
  obtain ⟨A,v,w⟩ := u
  obtain ⟨a,o,q⟩ := SingleZeroReceive.pack b.d v (fun x => returns (w x))
  obtain ⟨p,z,g⟩ := (SingleZeroFlow.padding b.d i).2 o
  refine ⟨_,allowed d.old z,fun x => ?_⟩
  let Y := pad ((b.d.d+1)*i) (spell d.g x s.w)
  have r := returns (w Y)
  have h : Conv (p ⬝ spell d.g x s.w) (state s (A Y)) :=
    (g _).trans ((lift (q Y) _).trans
      (reset (copiesReset (r.ordinary (.inl rfl)) _)))
  have j := runW s d.g p x
  rw [R,SingleList.first,app] at j
  have k := count (state s (A Y) ⬝ d.g) (copies d.g s.r)
  rw [size] at k
  exact before (merge (hit d (w Y)) k) (j.trans (lift (.ap h (.refl _)) _))

theorem action (u : Ready b) (d : Gate b) (m : Nat) :
    ∃ p n, Good s p ∧ m ≤ n ∧ SingleNet.Action p n (costG d) := by
  let i := debt b+s.r+m
  have g : i ≤ (b.d.d+1)*i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  let n := (b.d.d+1)*i-(debt b+s.r)
  obtain ⟨p,o,h⟩ := surround u d i
  have e : debt b+s.r+n=(b.d.d+1)*i := by unfold n i at *;omega
  refine ⟨p,n,o,by unfold i at *;omega,?_⟩
  intro x y a
  have q := merge (h x) a
  rw [e] at q
  exact before (countG d x) (SingleTail.finish q)

theorem deep (u : Ready b) : SinglePump.Deep (row s) := by
  obtain ⟨d⟩ := SingleZeroExit.choose b
  obtain ⟨p,n,o,g,h⟩ := action u d (costG d+D s+R s+1)
  have q : D s+R s < J s*(n-costG d) :=
    Nat.le_trans (show D s+R s+1 ≤ n-costG d by omega)
      (Nat.le_mul_of_pos_left _ (positive _))
  exact SingleWordDepth.deepen b.d.balance o h q

end FrontierResearch.SingleZeroAction
