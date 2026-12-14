import FrontierResearch.SingleFinalFlow

/-! Use the LD selector of the last layer for both consecutive increments. No external trigger is required. -/
namespace FrontierResearch.SingleFinalPair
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
open SingleFinalFlow (Flow End Stable stop pass join replace ret)
open SingleAdjacent (Reset Back)

open SingleOneGain (phase)
open SingleOneRamp (Lift)
open SingleSeries (old_pad)

theorem pairAt (e : End s) (r : Lift s e.v.a e.w j) (i : Nat) (q : i≤1) :
    ∃ G, Flow s G ∧ ∀ x, Added x (C s-1+(M s-1+j)-1+e.v.t+R s+i) (G x) := by
  let v := e.v
  let b := scale s (level s e.w)
  have u : Used s b := SingleFinalWidth.mul s (w := e.w) (by rw [e.last];exact Nat.le_refl _)
  obtain ⟨k,o,p⟩ := SingleOneGain.lasts v i q 0
  obtain ⟨a,d,f⟩ := r o
  let P := pad (b-1) (U s ⬝ a)
  have y : Good s P := old_pad _ (old_ap (old_u _) d)
  refine ⟨phase s P,SingleFinalFlow.pair y (fun _ h => h.onward u a),?_⟩
  intro x
  have c := SingleOneGain.large v
  apply p x _ (C s-1+(M s-1+j)) (by omega)
  rw [← Nat.add_assoc]
  apply f x _ (by omega)
  have z := SingleOneLoad.noTrigger v.one e.last P (term s s.w x)
  unfold phase
  have g : term s s.w x = term s (.D (.L e.w)) x := by unfold term;rw [e.last]
  rw [g] at z ⊢
  rw [show M s-1=M s-1-0 by rfl]
  exact SingleOneRamp.next v.one (SingleFinalPieces.pick v.one e.prev) (Nat.zero_le 1)
    x a _ (by omega) z

theorem sequence (e : End s) (m : Nat) :
    ∃ j, m ≤ j ∧ ∀ i, i ≤ m → ∃ G, Flow s G ∧ ∀ x, Added x (j+i) (G x) := by
  obtain ⟨n,r⟩ := SingleOneRamp.lift e.v.one e.prev
  let k := C s-1+(M s-1+n)-1+e.v.t+R s
  refine ⟨m*k,?_,?_⟩
  · exact Nat.le_mul_of_pos_right _ (by unfold k R;omega)
  induction m with
  | zero =>
    intro i q
    rw [Nat.zero_mul,show i=0 by omega]
    exact ⟨id,SingleFinalFlow.identity s,fun _ => .same (.refl _)⟩
  | succ m ih =>
    intro i h
    obtain ⟨a,b,u,v,rfl⟩ := SingleWordPhase.sum m i h
    obtain ⟨A,p,q⟩ := ih a u
    obtain ⟨G,y,z⟩ := pairAt e r b v
    rw [Nat.succ_mul,show m*k+k+(a+b)=m*k+a+(k+b) by omega]
    exact ⟨_,join p y,fun x => merge (q x) (z _)⟩

end FrontierResearch.SingleFinalPair
