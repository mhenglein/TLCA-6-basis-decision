import FrontierResearch.SingleFinalPieces

/-! Compose word operations while requiring the control pairs to preserve the receiver's result. -/
namespace FrontierResearch.SingleFinalFlow
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleOneTail (Route term base)
variable {w : Word} {a0 : Option Word}
open SingleFinalWidth (Used cap level scale)
open SingleLength (Added merge)

open SingleAdjacent (Reset Back)
open SingleWordList (runW)

structure End (s : Spec) where
  v : Data s
  two : 2 ≤ R s
  w : Word
  last : s.w=.D (.L w)
  prev : Route v.a w

theorem existsEnd (v : Data s) (r : 2 ≤ R s) (e : s.w=.D (.L w)) : Nonempty (End s) := by
  have u := v.route
  rw [e] at u
  have prev : ∀ {a}, Route a (.D (.L w)) → Route a w := by
    intro a t
    cases t with | both j => exact j
  exact ⟨⟨v,r,w,e,prev u⟩⟩

def stop (s : Spec) (j : Nat) : T 1 := U s ⬝ pad (j-2) k
def pass (s : Spec) (j : Nat) (p : T 1) := U s ⬝ pad (j-1) (U s ⬝ p)

structure Stable (s : Spec) (f : T 1) : Prop where
  constK : ∀ z, Reset f k z
  uu : Reset f (U s) (U s)
  stopK : ∀ {j}, Used s j → ∀ z, Reset f (stop s j) z
  onward : ∀ {j}, Used s j → ∀ p z, Reset f (pass s j p) z

def Flow (s : Spec) (A : T 1 → T 1) :=
  ∀ {b}, Good s b → ∃ q, Good s q ∧
    ∀ x f, Stable s f → Conv (b ⬝ A x) f → Conv (q ⬝ x) f

variable {A G : T 1 → T 1}

theorem identity (s : Spec) : Flow s id :=
  fun o => ⟨_,o,fun _ _ _ e => e⟩

theorem join (a : Flow s A) (b : Flow s G) : Flow s (fun x => G (A x)) := by
  intro t o
  obtain ⟨p,d,u⟩ := b o
  obtain ⟨q,e,v⟩ := a d
  exact ⟨_,e,fun x f g h => v x f g (u _ f g h)⟩

theorem replace (a : Flow s A) (e : ∀ x, Conv (A x) (G x)) : Flow s G := by
  intro t o
  obtain ⟨q,y,v⟩ := a o
  exact ⟨_,y,fun x f g h => v x f g ((Conv.ap (.refl _) (e x)).trans h)⟩

theorem ret (g : Conv x f) (w : Back f t) : Conv (app x t) f :=
  (lift g _).trans w


theorem pair (a : Good s p) (h : ∀ f, Stable s f → ∀ z, Reset f (U s ⬝ p) z) :
    Flow s (SingleOneGain.phase s p) := by
  intro b o
  refine ⟨_,allowed (old_u _) (allowed (old_ap (old_u _) a) o),?_⟩
  intro x f g u
  have i := (runW s (U s) (W s (U s ⬝ p) b) x).trans (SingleList.take (runW _ _ _ _) _)
  exact i.trans (ret u (SingleAdjacent.pair (h _ g _) (h _ g _) g.uu _))

end FrontierResearch.SingleFinalFlow
