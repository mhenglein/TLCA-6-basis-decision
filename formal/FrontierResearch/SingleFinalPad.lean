import FrontierResearch.SingleFinalPair

/-! Program arbitrary padding with an even K run. Couple a single coefficient to an odd run to realize the operation alone. -/
namespace FrontierResearch.SingleFinalPad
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

open SingleWordDepth (route)
open SingleRackCut (wrap)
open SingleWordList (runW)

theorem even (e : End s) (i : Nat) : Flow s (pad ((e.v.d+1)*(2*i))) := by
  intro b o
  refine ⟨_,SingleWordDepth.old o (2*i),?_⟩
  intro x f g h
  refine (wrap e.v b x _).trans (ret h ?_)
  apply SingleAdjacent.test (SingleAdjacent.endSame _ (g.constK _))
  rw [SingleAdjacent.Even,size,Nat.mul_assoc]
  omega

theorem odd (e : End s) (i : Nat) (o : Good s a) (u : ∀ f, Stable s f → Reset f a a) :
    Flow s (fun x => pad ((e.v.d+1)*(2*i+1)) (spell a x s.w)) := by
  intro b p
  refine ⟨_,allowed o (SingleWordDepth.old p (2*i+1)),?_⟩
  intro x f g h
  have m := (runW s a (route s b (2*i+1)) x).trans (SingleList.take (wrap e.v b _ _) _)
  refine m.trans (ret h ?_)
  apply SingleAdjacent.test (SingleAdjacent.constant _ (g.constK _) (SingleAdjacent.any g.constK _)
    (SingleAdjacent.endSame _ (u f g)))
  rw [SingleAdjacent.Even,List.length_append,size,size,Nat.succ_mul (2*i),Nat.mul_assoc]
  omega

theorem padding (e : End s) (n : Nat) : Flow s (pad n) := by
  let m := 2*(e.v.d+1)-1
  obtain ⟨j,_,r⟩ := SingleFinalPair.sequence e m
  obtain ⟨i,l,u,c⟩ := SingleWordPhase.congruence (2*(e.v.d+1)) (j+n) (by omega)
  obtain ⟨G,a,t⟩ := r i (by unfold m;omega)
  apply replace (join (even e l) a)
  intro x
  have z : (e.v.d+1)*(2*l)=j+i+n := by
    rw [← Nat.mul_assoc,Nat.mul_comm (e.v.d+1) 2]
    omega
  rw [z]
  exact SingleLength.remove _ _ (t _)

theorem stage (e : End s) (o : Good s a) (h : ∀ f, Stable s f → Reset f a a) :
    Flow s (fun x => spell a x s.w) := by
  let m := 2*(e.v.d+1)-1
  obtain ⟨j,b,r⟩ := SingleFinalPair.sequence e m
  obtain ⟨i,l,u,c⟩ := SingleWordAdjust.odd j (e.v.d+1) (by unfold m at b;omega) (Nat.succ_pos _)
  obtain ⟨G,p,t⟩ := r i u
  apply replace (join (odd e l o h) p)
  intro x
  rw [← c]
  exact SingleTail.finish (t _)

theorem stopStage (e : End s) (u : Used s j) : Flow s (fun x => spell (stop s j) x s.w) :=
  stage e (old_ap (old_u _) (SingleSeries.old_pad _ (old_k _))) (fun _ h => h.stopK u _)

theorem passStage (e : End s) (u : Used s j) (o : Good s p) :
    Flow s (fun x => spell (pass s j p) x s.w) :=
  stage e (old_ap (old_u _) (SingleSeries.old_pad _ (old_ap (old_u _) o))) (fun _ h => h.onward u _ _)

end FrontierResearch.SingleFinalPad
