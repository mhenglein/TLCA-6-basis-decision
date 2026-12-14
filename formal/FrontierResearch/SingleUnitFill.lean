import FrontierResearch.SingleUnitFlow

/-! Program an arbitrary fixed prefix by one append per slot. All unused entries, including the reversed controls, come later. -/
namespace FrontierResearch.SingleUnitFill
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleSoleBase (P)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case oldBp bpAct)
open SingleUnitFlow (Flow join)
open SingleZeroPrescribe (Fill)

theorem write (c : Case s) (v : SingleLine.Valid (row s) l) :
    ∃ r, r.length=l.length*P s ∧ Flow s (fun x => app x l) r := by
  induction l with
  | nil => exact ⟨[],by rw [List.length_nil,Nat.zero_mul],SingleUnitFlow.empty s⟩
  | cons p l ih =>
    obtain ⟨t,h,u⟩ := ih (fun _ e => v _ (.tail _ e))
    obtain ⟨r,z,k⟩ := SingleUnitFlow.last c (v _ (.head _))
    exact ⟨t++r,by rw [List.length_append,List.length_cons,Nat.succ_mul,h,z],join k u⟩

theorem fill (c : Case s) (n : Nat) : ∃ h, n ≤ h ∧ Fill s n h := by
  refine ⟨n+1+n*P s,by omega,?_⟩
  intro p o
  obtain ⟨l,b,v,q⟩ := SingleRackConfig.program s n p o
  obtain ⟨r,h,u⟩ := write c v
  obtain ⟨a,j,t⟩ := u (oldBp (old_k _))
  refine ⟨a,l++(k::r),j,fun x => ?_,?_,fun i e => SingleSpot.right _ (q i e)⟩
  · rw [append]
    exact (t x).trans (lift (bpAct c k _) _)
  rw [List.length_append,List.length_cons,h,b];omega

end FrontierResearch.SingleUnitFill
