import FrontierResearch.SingleZeroPrescribe

/-! Bound the number of leading K's in every prefix selector before programming any slots. The controls are used only after their first application. -/
namespace FrontierResearch.SingleZeroSelector
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good)
open SingleBlankBase (Layers rank)
open SingleSeries (old_pad)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (cost)
open SingleBlankChoice (fixed selectAt oldAt)
open SingleBlankLayer (width inc)
variable {v : Layers}

def bound (s : Spec) : Layers → Nat
  | .seed => R s
  | .one v => bound s v+R s
  | .both v => bound s v+width s (inc s v)

def sel (s : Spec) (v : Layers) : T 1 := selectAt s (pad s.r (U s)) v

theorem old (s : Spec) (v : Layers) : Good s (sel s v) :=
  oldAt (old_pad _ (old_u _)) _

theorem form (s : Spec) (v : Layers) :
    ∃ i, i ≤ bound s v ∧ ((s.r ≤ i ∧ sel s v=pad i (U s)) ∨
      (R s ≤ i ∧ ∃ a, sel s v=pad i (U s ⬝ a))) := by
  induction v with
  | seed => exact ⟨s.r,Nat.le_succ _,.inl ⟨Nat.le_refl _,rfl⟩⟩
  | one v ih =>
    exact ⟨R s,Nat.le_add_left _ _,.inr ⟨Nat.le_refl _,_,rfl⟩⟩
  | both v ih =>
    rw [bound,sel,selectAt]
    split
    · obtain ⟨i,f,h⟩ := ih
      let j := cost s.w (inc s v)+rank s
      refine ⟨j+i,?_,?_⟩
      · clear h
        unfold SingleBlankLayer.width SingleBlankLayer.amount j;omega
      rcases h with ⟨b,u⟩|⟨b,a,u⟩
      · left
        exact ⟨by omega,by rw [SingleLength.pad_add j i,← u];rfl⟩
      right
      exact ⟨by omega,a,by rw [SingleLength.pad_add j i,← u];rfl⟩
    · clear ih
      refine ⟨width s (inc s v)-1,by omega,.inr ⟨?_,_,rfl⟩⟩
      have := SingleBlankTrigger.range s
      unfold SingleBlankLayer.width SingleBlankLayer.amount
      omega

def Same (s : Spec) (v : Layers) (p : T 1) :=
  ∀ z, Conv (p ⬝ z) (pad (rank s-1) (sel s v))

theorem same (s : Spec) (v : Layers) : Same s v (fixed s (sel s v)) := by
  intro z
  have h := SingleBlankTrigger.range s
  unfold fixed
  rw [show rank s=rank s-1+1 by omega]
  exact k_two _ _

structure Returns (s : Spec) (n : Nat) (f : T 1) : Prop where
  ordinary : ∀ {p}, SingleZeroFlow.Control s p → Conv (f ⬝ p) f
  extra : ∀ {v p}, bound s v ≤ n → Same s v p → Conv (f ⬝ p) f

def Resets (f : T 1) (l : Terms) := ∀ x ∈ l, Conv (f ⬝ x) f

theorem copiesReset (h : Conv (f ⬝ p) f) (i : Nat) : Resets f (copies p i) := by
  intro x e
  rw [(List.mem_replicate.mp e).2]
  exact h

theorem reset (u : Resets f l) : Conv (app f l) f := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    exact (lift (u a (.head _)) _).trans (ih fun x h => u _ (.tail _ h))

theorem pop (u : Resets f (x::l)) : Resets f l := fun _ h => u _ (.tail _ h)

theorem join (h : Resets f l) (g : Resets f t) : Resets f (l++t) := by
  intro a e
  rcases List.mem_append.mp e with w|w
  · exact h a w
  exact g a w

end FrontierResearch.SingleZeroSelector
