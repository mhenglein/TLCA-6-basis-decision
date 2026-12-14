import FrontierResearch.SingleFinalPad

/-! Remove any layer with a stop control or give its predecessor to U with the chosen parameter. Two such controls suffice because the last LD supplies its own trigger. -/
namespace FrontierResearch.SingleFinalPeel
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

open SingleFinalPad (stage padding stopStage passStage)

def Both (s : Spec) (F : T 1 → T 1) :=
  Flow s F ∧ ∀ {a}, Good s a → Flow s (fun x => U s ⬝ a ⬝ F x)

variable {G F : T 1 → T 1}

theorem sendOne (e : End s) (v : Flow s (fun x => spell (U s ⬝ p) x s.w)) :
    Flow s (fun x => x ⬝ p) := by
  apply replace (join (padding e (C s-1)) v)
  intro x
  obtain ⟨t,g,h⟩ := SingleOneLoad.endD e.v.one e.last p (pad (C s-1) x)
  exact h.trans (.ap (SingleTail.finish g) (.refl _))

theorem sendTwo (e : End s) (v : Flow s (fun x => spell (U s ⬝ p) x s.w)) :
    Flow s (fun x => x ⬝ p ⬝ p) := by
  apply replace (join (padding e (C s-2)) v)
  intro x
  let y := pad (C s-2) x
  have t := SingleRackStart.slot e.v.one p (spell (U s ⬝ p) y e.w) (U s ⬝ p)
  let b := spell p (U s ⬝ p) s.w
  let l := b :: copies p (R s-2)
  obtain ⟨r,g,h⟩ := SingleRackStart.stock e.v.one e.w p p
  have i := e.two
  have k : ((p :: r) ++ l).length=C s-2 := by
    rw [List.length_append,List.length_cons,g,C,e.last,show load s (.D (.L e.w))=
      load s (.L e.w)+1 by rfl]
    unfold l
    rw [List.length_cons,size,load,load,lefts,rights,Nat.succ_mul]
    have := e.v.one
    unfold M R at *
    omega
  have q : spell (U s ⬝ p) y s.w =
      U s ⬝ p ⬝ spell (U s ⬝ p) y e.w ⬝ (U s ⬝ p) := by
    generalize y = z
    rw [e.last]
    rfl
  rw [← show y=pad (C s-2) x from rfl,q]
  rw [show R s=R s-2+2 by omega,SingleList.final,SingleList.final,append,append] at t
  refine t.trans (lift (lift ?_ [p]) [p])
  exact (SingleList.take (h y) l).trans (erase _ _ k)

theorem single (e : End s) (v : Flow s (fun x => term s (.L w) (G x))) :
    Both s (fun x => term s w (G x)) := by
  have b := SingleFinalWidth.single s
  constructor
  · have t : Flow s _ := stopStage e b
    unfold stop at t
    apply replace (join v (sendTwo e t))
    exact fun x => SingleFinalPieces.projectA e.v.one e.two _ _
  intro p o
  have t : Flow s _ := passStage e b o
  unfold pass at t
  apply replace (join v (sendTwo e t))
  exact fun x => select s _ _ _

theorem dual (e : End s) (q : Route a0 w) (h : cap s (.D (.L w)) ≤ cap s s.w)
    (v : Flow s (fun x => term s (.D (.L w)) (G x))) : Both s (fun x => term s w (G x)) := by
  have b := SingleFinalWidth.mul s h
  constructor
  · have t : Flow s _ := stopStage e b
    unfold stop at t
    apply replace (join v (sendOne e t))
    exact fun x => SingleFinalPieces.projectB e.v.one e.two q _
  intro p o
  have t : Flow s _ := passStage e b o
  unfold pass at t
  apply replace (join v (sendOne e t))
  exact fun x => SingleFinalPieces.pick e.v.one q _ _ _ (.same (.refl _))

theorem peel (e : End s) (q : Route a0 w) (h : cap s w ≤ cap s s.w)
    (v : Both s (fun x => term s w (G x))) : Both s (fun x => U s ⬝ base s a0 (G x)) := by
  induction q with
  | start | resume => exact v
  | single _ ih => exact ih h (single e v.1)
  | @both a w y ih =>
    have j := SingleFinalWidth.atLeast s (cap s w)
    have i : cap s w ≤ cap s s.w := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans j h)
    exact ih i (dual e y h v.1)

theorem operations (e : End s) : Both s (fun x => U s ⬝ x) := by
  have u : Flow s _ := stage (a := U s) e (old_u _) (fun _ h => h.uu)
  have v : Flow s (fun x => term s (.D (.L e.w)) (pad e.v.t x)) := by
    have f : (fun x : T 1 => term s (.D (.L e.w)) (pad e.v.t x)) =
        (fun x => spell (U s) (pad e.v.t x) s.w) := by rw [e.last];rfl
    rw [f]
    intro b o
    exact join (padding e e.v.t) u o
  have i : cap s (.D (.L e.w)) ≤ cap s s.w := by rw [e.last];exact Nat.le_refl _
  have j := SingleFinalWidth.atLeast s (cap s e.w)
  have b := peel e e.prev (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans j i)) (dual e e.prev i v)
  have t (x : T 1) := SingleTail.finish (e.v.adds (pad e.v.t x))
  exact ⟨replace b.1 (fun x => .ap (.refl _) (t x)),
    fun o => replace (b.2 o) (fun x => .ap (.refl _) (.ap (.refl _) (t x)))⟩

end FrontierResearch.SingleFinalPeel
