import FrontierResearch.SingleUnitBase

/-! Record the actual list of reversed controls. The same calculation works for unrestricted and restricted stage lists. -/
namespace FrontierResearch.SingleUnitFlow
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good read)
open SingleSoleBase (P)
open SingleSoleFire (fire one)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case bp oldBp basic balance three)

def Valid (S : T 1 → Prop) (l : Terms) := ∀ x ∈ l, S x

def Flow (s : Spec) (A : T 1 → T 1) (l : Terms) :=
  ∀ {b}, Good s b → ∃ q, Good s q ∧ ∀ x, Conv (q ⬝ x) (app (b ⬝ A x) l)

variable {A G : T 1 → T 1} {S : T 1 → Prop}

theorem join (u : Flow s A l) (v : Flow s G t) : Flow s (fun x => G (A x)) (t++l) := by
  intro b o
  obtain ⟨q,h,r⟩ := v o
  obtain ⟨p,k,g⟩ := u h
  exact ⟨p,k,fun x => (g x).trans (SingleList.take (r _) _)⟩

theorem change (u : Flow s A l) (h : ∀ x, Conv (A x) (G x)) : Flow s G l := by
  intro b o
  obtain ⟨p,k,g⟩ := u o
  exact ⟨p,k,fun x => (g x).trans (lift (.ap (.refl _) (h x)) _)⟩

theorem empty (s : Spec) : Flow s id [] := fun o => ⟨_,o,fun _ => .refl _⟩

theorem stage (c : Case s) (o : Good s a) :
    Flow s (fun x => spell a x s.w) [a] := by
  intro b h
  refine ⟨_,allowed o h,fun x => ?_⟩
  have f := SingleWordList.runW s a b x
  rw [one c.d] at f
  exact f

theorem padding (c : Case s) (n : Nat) : Flow s (pad n) (copies k n) := by
  induction n with
  | zero => exact empty s
  | succ n ih =>
    rw [first]
    exact change (join ih (stage c (old_k _))) fun x => padK (balance c) _

theorem valid (a : Valid S l) (b : Valid S t) : Valid S (l++t) := by
  intro x h
  rcases List.mem_append.mp h with v|v
  · exact a _ v
  exact b _ v

theorem same (h : S a) (n : Nat) : Valid S (copies a n) := by
  intro x u
  exact (List.mem_replicate.mp u).2.symm ▸ h

theorem only (h : S a) : Valid S [a] := fun _ e => (List.mem_singleton.mp e).symm ▸ h

theorem last (c : Case s) (o : Good s a) :
    ∃ r, r.length=P s ∧ Flow s (fun x => x ⬝ a) r := by
  have b := three c
  rcases c.d.ending with ⟨v,e⟩|⟨v,e⟩
  · refine ⟨_,?_,change (join (padding c (P s-1)) (stage c (oldBp o))) ?_⟩
    · rw [List.length_append,size,List.length_cons,List.length_nil];omega
    intro x
    obtain ⟨w,m,q⟩ := SingleWordList.lastE e (bp s a) [a]
    rw [List.length_cons,List.length_nil,Nat.mul_one] at q
    have h := read (basic c a) (pad (P s-1) x) s.w
    rw [m] at h
    exact h.trans (skip _ (by unfold P;omega) [a])
  refine ⟨_,?_,change (join (padding c (P s-1)) (stage c (old_ap (old_u _) o))) ?_⟩
  · rw [List.length_append,size,List.length_cons,List.length_nil];omega
  intro x
  rw [e]
  have h := SingleBlankTrigger.trigger (SingleSoleFire.basic c.d a) v (pad (P s-1) x)
    (spell a (U s ⬝ a) s.w)
  rw [SingleBlankTrigger.cost,Nat.mul_one,show lefts v+rights v+1=P s-1 by
    rw [P,J,D,e,lefts,lefts,rights,rights];omega] at h
  exact (fire c.d a _ _).trans (.ap (SingleTail.finish h) (.refl _))

end FrontierResearch.SingleUnitFlow
