import FrontierResearch.SingleUnitLayout

/-! For the three startup applications use only K, U and a stage whose last two slots can address the unique group. -/
namespace FrontierResearch.SingleUnitApply
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (emit sizeE read)
open SingleBlankBase (eval rank)
open SingleSoleFire (one)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case)
open SingleUnitFlow (Flow join change stage padding)
open SingleUnitFrame (Frame Q)
variable {b : Frame s}
open SingleUnitLayout (Layout H sh writesH sizeH)
variable {d : Layout b}
open SingleSoleLast (under)
open SingleUnitFlow (only)

def Control (d : Layout b) (p : T 1) := p=k ∨ p=U s ∨ ∃ a, p=H d a

theorem child (c : Case s) (x : T 1) : under s c.d.v x=x := by
  have h := SingleUnitBase.groups c
  generalize c.d.v=v at h ⊢
  induction v with
  | seed => rfl
  | one => contradiction
  | both _ ih => exact ih h

theorem clean (c : Case s) :
    Flow s (fun x => eval s x c.d.v) ([U s]++copies k c.d.t) := by
  apply change (join (padding c c.d.t) (stage c (old_u _)))
  intro x
  rw [SingleSoleBase.writes c.d]
  exact SingleSoleCorrect.evalConv s _ (SingleTail.finish (c.d.adds _))

theorem two (d : Layout b) (p : T 1) (f : T 1) (e : s.w=.L w)
    (t : p=pad 2 f) (x : T 1) :
    Conv (spell (H d p) (pad (Q b-2) x) s.w) (x ⬝ pad 1 f ⬝ p) := by
  let l := emit (H d p) (sh d p) w ++ emit d.F d.t s.w
  have v : emit (H d p) (sh d p) s.w=l++[spell p d.F s.w,p] := by
    conv => lhs;arg 3;rw [e]
    rw [emit];unfold l sh;rw [List.append_assoc]
  have u := sizeE (H d p) (sh d p) s.w
  rw [v,List.length_append,List.length_cons,List.length_cons,List.length_nil,sizeH] at u
  have h := read (writesH d p) (pad (Q b-2) x) s.w
  rw [v] at h
  have a : Conv (spell p d.F s.w) (pad 1 f) := by
    have r : rank s=1 := by rw [rank,e]
    rw [t,show 2=rank s+1 by omega,SingleLength.pad_add]
    exact SingleSoleFire.fix b.c.d _ _
  exact h.trans ((skip _ (by unfold Q J D;omega) _).trans
    (.ap (.ap (.refl _) a) (.refl _)))

theorem pair (d : Layout b) (p : T 1) (e : s.w=.D (.L w)) (x : T 1) :
    Conv (spell (H d p) (pad (Q b-2) x) s.w) (x ⬝ p ⬝ H d p) := by
  let l := (emit (H d p) (sh d p) w ++ emit d.F d.t s.w) ++ [spell p d.F s.w]
  have v : emit (H d p) (sh d p) s.w=l++[p,H d p] := by
    conv => lhs;arg 3;rw [e]
    rw [emit,emit];unfold l sh
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have u := sizeE (H d p) (sh d p) s.w
  rw [v,List.length_append,List.length_cons,List.length_cons,List.length_nil,sizeH] at u
  have h := read (writesH d p) (pad (Q b-2) x) s.w
  rw [v] at h
  exact h.trans (skip _ (by unfold Q J D;omega) _)

end FrontierResearch.SingleUnitApply
