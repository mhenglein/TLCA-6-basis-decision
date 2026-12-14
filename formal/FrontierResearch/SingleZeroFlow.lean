import FrontierResearch.SingleBlankCriterion
import FrontierResearch.SingleDualList
import FrontierResearch.SingleRackConfig

/-! A stage acts on the receiver input and leaves controls behind it. A fixed list of controls is chosen before either the receiver or the input. -/
namespace FrontierResearch.SingleZeroFlow
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good runW)
open SingleBlankBase (Data)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}

def Control (s : Spec) (z : T 1) := z=k ∨ z=U s ∨ ∃ a, z=U s ⬝ a
def Valid (s : Spec) (t : Terms) := ∀ z ∈ t, Control s z

def Flow (s : Spec) (A : T 1 → T 1) (t : Terms) :=
  Valid s t ∧ ∀ {b}, Good s b → ∃ q, Good s q ∧ ∀ x, Conv (q ⬝ x) (app (b ⬝ A x) t)

def Can (s : Spec) (A : T 1 → T 1) := ∃ t, Flow s A t

variable {A G : T 1 → T 1}

theorem join (u : Flow s A l) (v : Flow s G t) :
    Flow s (fun x => G (A x)) (t++l) := by
  constructor
  · intro x e
    rcases List.mem_append.mp e with h|h
    · exact v.1 _ h
    exact u.1 _ h
  intro b o
  obtain ⟨q,h,r⟩ := v.2 o
  obtain ⟨p,k,g⟩ := u.2 h
  exact ⟨p,k,fun x => (g x).trans (SingleList.take (r _) _)⟩

theorem change (u : Flow s A l) (h : ∀ x, Conv (A x) (G x)) : Flow s G l := by
  refine ⟨u.1,?_⟩
  intro b o
  obtain ⟨p,k,g⟩ := u.2 o
  exact ⟨p,k,fun x => (g x).trans (lift (.ap (.refl _) (h x)) _)⟩

theorem nil (s : Spec) : Flow s id [] :=
  ⟨(fun _ h => by cases h),fun o => ⟨_,o,fun _ => .refl _⟩⟩

theorem one (o : Good s a) (h : Control s a) :
    Flow s (fun x => spell a x s.w) (copies a (R s)) := by
  refine ⟨?_,fun ob => ⟨_,allowed o ob,runW s _ _⟩⟩
  intro x m
  have b := (List.mem_replicate.mp m).2
  exact b.symm ▸ h

theorem stage (s : Spec) : Flow s (fun x => spell (U s) x s.w) (copies (U s) (R s)) :=
  one (old_u _) (.inr (.inl rfl))

theorem partialU (o : Good s p) :
    Flow s (fun x => spell (U s ⬝ p) x s.w) (copies (U s ⬝ p) (R s)) :=
  one (old_ap (old_u _) o) (.inr (.inr ⟨_,rfl⟩))

theorem padding (d : Data s) (i : Nat) : Flow s (pad ((d.d+1)*i)) (copies k (i*R s)) := by
  induction i with
  | zero => rw [Nat.mul_zero,Nat.zero_mul];exact nil s
  | succ i ih =>
    rw [Nat.mul_succ,Nat.succ_mul i (R s),SingleList.split]
    apply change (join (one (old_k _) (.inl rfl)) ih)
    intro x
    rw [SingleLength.pad_add]
    exact SingleTail.pad_conv (padK d.balance x) _

theorem combine (a : Can s A) (b : Can s G) : Can s (fun x => G (A x)) := by
  obtain ⟨_,u⟩ := a
  obtain ⟨_,v⟩ := b
  exact ⟨_,join u v⟩

theorem replace (a : Can s A) (h : ∀ x, Conv (A x) (G x)) : Can s G := by
  obtain ⟨_,u⟩ := a
  exact ⟨_,change u h⟩

end FrontierResearch.SingleZeroFlow
