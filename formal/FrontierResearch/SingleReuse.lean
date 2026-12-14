import FrontierResearch.SingleChain
import FrontierResearch.SingleArity

/-! A returned five-slot term can be reused. Every positive height suffices. -/
namespace FrontierResearch.SingleReuse
open T SingleWire SingleLength SingleRear SingleFactor
open SingleSeries (pad)

open SingleShape (Block dot)
open SingleRetract (eval)
open SingleSeries (old_pad)
open SingleChain (build old_build count extract)
open LastBlock (basis)

variable {r : Block} {w h i : Nat} {p : T 1}

/-- The same stored term must be returned under one or more K's, uniformly in
its parameter. The number h counts K's after the first. -/
def Returns (r : Block) (w h : Nat) : Prop :=
  ∀ y, Conv (eval (store r w y) r) (pad (h+1) (store r w y))

def Saves (r : Block) (w i : Nat) (p : T 1) :=
  Known r p ∧ ∀ x, Conv (p ⬝ x) (store r w (pad i x))

theorem start (v : Returns r w h) : Saves r w h (build r w h) := by
  refine ⟨old_build _ _ _,fun x => ?_⟩
  exact SingleTail.finish (d := h+2)
    (SingleTail.shift (arg k (v _)) (count r w h x))

def sendK (r : Block) (p : T 1) : Nat → T 1
  | 0 => p
  | n+1 => W r k (sendK r p n)

theorem old_sendK (o : Known r p) (n : Nat) : Known r (sendK r p n) := by
  induction n with
  | zero => exact o
  | succ n ih => exact known (old_k _) ih

theorem supply (r : Block) (p x : T 1) (n : Nat) :
    Added (p ⬝ pad n x) n (sendK r p n ⬝ x) := by
  induction n generalizing x with
  | zero => exact .same (.refl _)
  | succ n ih =>
    rw [show pad (n+1) x = pad n (k ⬝ x) from pad_add n 1 x]
    exact .push (ih _) (act _ _ _ _)

/-- The new payload gets h+1 more K's. The h+2 outstanding arguments
are absorbed by the outer K from base and the h+1 from Returns. -/
theorem next (v : Returns r w h) (s : Saves r w i p) :
    Saves r w (i+(h+1)) (sendK r (W r p (base r)) (h+1)) := by
  refine ⟨old_sendK (known s.1 (base_old _)) _,fun x => ?_⟩
  let z := pad (h+1) x
  have u := (arg (base r) (s.2 z)).trans ((load _ _).trans (arg k (v _)))
  have t := merge (extra (.same u) (eval z r))
    (SingleTail.shift (act r p (base r) z) (supply r (W r p (base r)) x (h+1)))
  rw [pad_add]
  rw [show 0+1+(h+1)=h+2 by omega] at t
  exact SingleTail.finish (d := h+2) t

theorem many (v : Returns r w h) (n : Nat) :
    ∃ i p, n ≤ i ∧ Saves r w i p := by
  induction n with
  | zero => exact ⟨_,_,Nat.zero_le _,start v⟩
  | succ n ih =>
    obtain ⟨i,p,a,s⟩ := ih
    exact ⟨i+(h+1),_,by omega,next v s⟩

theorem decode (s : Saves r w (i+2) p) : Depth r i := by
  refine ⟨_,known s.1 (old_ap (old_u _) (old_pad 4 (old_k _))),fun x => ?_⟩
  have v := (act r p (U r ⬝ pad 4 k) x).trans
    ((act _ _ _ _).trans (push (.ap (s.2 x) (k_two _ _)) _))
  exact v.trans ((push (extract _ _ _) _).trans ((push (k_two _ _) _).trans (k_two _ _)))

theorem unbounded (v : Returns r w h) (n : Nat) : ∃ j, n ≤ j ∧ Depth r j := by
  obtain ⟨i,p,a,s⟩ := many v (n+2)
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
  exact ⟨j,Nat.le_of_add_le_add_right a,decode s⟩

theorem criterion (v : Returns r w h) :
    Complete (basis (rule r)) ↔ SingleLeaf.chosen true r := by
  obtain ⟨j,a,d⟩ := unbounded v 2
  exact SingleParity.with_wrapper d a

theorem chain (c : Chain w (h+1) r) : Complete (basis (rule r)) := by
  apply (criterion (w := w) (h := h) (fun _ => read c)).mpr
  cases h with
  | zero =>
    cases c with
    | cons _ t => cases t; simp [SingleLeaf.chosen]
  | succ _ => exact mixed c

theorem right (s : Block) :
    Complete (basis (rule (.fork s dot))) ↔ s ≠ dot := by
  cases s with
  | leaf i =>
    match i with
    | none => exact ⟨fun h => (SingleArity.blocked h).elim,fun h => (h rfl).elim⟩
  | fork a b =>
    exact ⟨fun _ h => (nomatch h),fun _ => chain (h := 0) (w := weight (.fork a b)) (.cons rfl .nil)⟩

theorem triple : Complete (basis (rule (.fork (.fork dot dot) dot))) :=
  (right _).mpr (fun h => nomatch h)

theorem cascade (h : Nat) : Complete (basis (SingleCascade.rule (h+1))) :=
  chain (SingleChain.squares _)

end FrontierResearch.SingleReuse
