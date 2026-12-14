import FrontierResearch.SingleSeed

/-! Uniform exclusions for first-parameter words. The score is a partial natural number. A failed prefix stays failed regardless of later letters. -/
namespace FrontierResearch.SingleWordTest
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord SingleBalance SingleHot SingleYield
open SingleShape (Block dot)
open LastBlock (basis)

theorem failed (ps ts : List Block) (w : Word) (b : SingleBare.Bad w) :
    ¬ Complete (basis (rule ps w ts)) := by
  cases ps with
  | nil =>
    cases ts with
    | nil => exact SingleHeat.zero b
    | cons => exact SingleSeal.blocked _ _ _ b (by simp)
  | cons => exact SingleSeal.blocked _ _ _ b (by rw [List.length_cons];omega)

theorem necessary {ps ts : List Block} {w : Word} (h : Complete (basis (rule ps w ts))) :
    ∃ d, SingleBalance.score w = some (d+1) := by
  cases v : SingleBalance.score w with
  | none => exact (failed _ _ _ (by intro i q;rw [v] at q;contradiction) h).elim
  | some d =>
    cases d with
    | zero => exact (failed _ _ _ (fun _ q => Option.some.inj (q.symm.trans v)) h).elim
    | succ d => exact ⟨_,rfl⟩

theorem positive {ps ts : List Block} {w : Word}
    (h : Complete (basis (rule (dot :: dot :: ps) (.D w) ts))) :
    ∃ d, SingleBalance.score (.D w) = some d ∧ ts.length+1 < d := by
  obtain ⟨d,e⟩ := necessary h
  exact ⟨_,e,Nat.lt_of_not_ge (fun v => SingleLastD.blocked ps ts e v h)⟩

theorem ld (ps ts : List Block) : ¬ Complete (basis (rule ps (.D .start) ts)) :=
  failed _ _ _ (fun _ e => Option.some.inj e.symm)

inductive Ending : Word → Prop
  | dd : Ending (.D (.D w))
  | d : Ending w → Ending (.D w)
  | ld : Ending w → Ending (.D (.L w))

theorem later (v : Ending w) : HasD w := by
  cases v <;> intro i <;> cases i <;> intro h <;> cases h

theorem suffixZero {ts : List Block} (q : Path (rule [] w ts) a .u)
    (g : Strong (rule [] w ts) z p) : Strong (rule [] w ts) z (a ⋄ p ⋄ a) := by
  intro x y
  refine early (ap (SingleHeat.call q p a x) y) ?_
  let d := form p x w
  let l := fill p ts ++ [y]
  have s : 1 ≤ l.length := by simp [l]
  have h : Arrive (rule [] w ts) (stack (a ⋄ d ⋄ p) l) z 2 := by
    generalize l = t at *
    cases t with
    | nil => contradiction
    | cons v t =>
      refine early (lift (SingleHeat.call q d p v) t) ?_
      rw [← stack_append]
      exact stackHot g (form d v w :: d :: (fill d ts ++ t)) (by simp)
  unfold l at h
  rw [stack_append] at h
  exact h

theorem suffixOne {ts : List Block} (q : Path (rule [dot] w ts) a .u)
    (g : Strong (rule [dot] w ts) z p) : Strong (rule [dot] w ts) z (a ⋄ p ⋄ a) := by
  intro x y
  refine early (ap (SingleSeed.call q p a x) y) ?_
  have i := SingleSeed.call q p (form p x w) p
  have h := stackHot (used g w x) (p :: form p p w :: p :: fill p ts) (by simp)
  have m := early i h
  have v := afterwards m (fill p ts ++ [y])
  rw [stack_append] at v
  exact lower v (Nat.le_add_right _ _)

theorem zero {ts : List Block} (q : Path (rule [] w ts) a .u) (g : HasD w) (z : Raw)
    (v : Ending u) : Strong (rule [] w ts) z (form a z u) := by
  induction v with
  | dd => exact (SingleHeat.holds q g z _).2.2
  | d _ ih => exact right ih _
  | ld _ ih => exact suffixZero q ih

theorem one {ts : List Block} (q : Path (rule [dot] w ts) a .u) (g : HasD w) (z : Raw)
    (v : Ending u) : Strong (rule [dot] w ts) z (form a z u) := by
  induction v with
  | dd => exact (SingleSeed.holds q g z _).2.2
  | d _ ih => exact right ih _
  | ld _ ih => exact suffixOne q ih

theorem two (m : Nat) (ts : List Block) {w : Word} (e : Ending w)
    (h : Complete (basis (rule (List.replicate m dot) w ts))) :
    ∃ d, SingleBalance.score w = some d ∧ ts.length+1 < d := by
  obtain ⟨d,g⟩ := necessary h
  match m with
  | 0 =>
    refine ⟨_,g,Nat.lt_of_not_ge (fun u => exclude [] ts (sound g) u ?_ h)⟩
    intro a q z l b
    exact lower (stackHot (zero q (later e) z e) l b) (by decide)
  | 1 =>
    refine ⟨_,g,Nat.lt_of_not_ge (fun u => exclude [dot] ts (sound g) u ?_ h)⟩
    intro a q z l b
    exact lower (stackHot (one q (later e) z e) l b) (by decide)
  | m+2 =>
    cases e <;> exact positive (ps := List.replicate m dot) h

end FrontierResearch.SingleWordTest
