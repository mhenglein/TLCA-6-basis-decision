import FrontierResearch.SingleZeroTwo

/-! Double the suffix of layers by cancelling the second stripped prefix. The result at terminal LD is a B over at least two layers. -/
namespace FrontierResearch.SingleZeroRepeat
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good)
open SingleBlankBase (Layers Data B eval)
open SingleSeries (old_pad)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleZeroFlow (Can)
open SingleOneTail (base)
open SingleBlankLayer (width inc acts)
variable {v : Layers}
open SingleZeroFlow (stage combine replace)
open SingleZeroFrame (Frame wide)
variable {b : Frame s}
open SingleZeroAction (Ready)
open SingleZeroCorrect (put)
open SingleZeroMarked (value)

def plus (v : Layers) : Layers → Layers
  | .seed => .one v
  | .one t => .one (plus v t)
  | .both t => .both (plus v t)

theorem over (s : Spec) (v t : Layers) (x : T 1) :
    eval s x (plus v t)=eval s (eval s x v) t := by
  induction t with
  | seed => rfl
  | one t ih => rw [plus,eval,ih];rfl
  | both t ih => rw [plus,eval,ih];rfl

theorem last (d : Data s) (e : s.w=.D (.L w)) : ∃ v, d.v=.both v := by
  have g := d.word
  rw [e] at g
  cases h : d.v with
  | seed =>
    rw [h,SingleBlankBase.encode] at g
    cases p : d.a <;> rw [p,SingleBlankBase.start] at g <;> contradiction
  | one v => rw [h,SingleBlankBase.encode] at g;contradiction
  | both v => exact ⟨v,rfl⟩

theorem double (d : Data s) (e : s.w=.D (.L w)) :
    ∃ v, v ≠ .seed ∧ Can s (fun x => B s (value d v x)) := by
  obtain ⟨v,h⟩ := last d e
  refine ⟨plus d.v v,?_,?_⟩
  · cases v <;> intro h <;> contradiction
  apply replace (combine ⟨_,stage s⟩ (SingleZeroCorrect.clean d))
  intro x
  change Conv (eval s (spell (U s) x s.w) d.v) _
  rw [SingleBlankBase.writes d,h,value,over]
  exact .refl _

theorem add {A : T 1 → T 1} (d : Data s) (e : s.w=.D (.L w)) (u : Can s A) (o : Good s p) :
    Can s (fun x => A x ⬝ p) := combine u (put d e o)

theorem wide (d : Data s) (e : s.w=.D (.L w)) (r : 3 ≤ R s)
    (u : Can s (fun x => B s (value d v x))) : ∃ b : Frame s, Ready b := by
  obtain ⟨b,a,_,o,h⟩ := SingleZeroMarked.choose d v (n := 0) (.inl rfl)
  refine ⟨b,_,?_,h⟩
  have t := old_pad (width s (inc s v)-1) (old_ap (old_u _) o)
  apply replace (add d e u t)
  intro x
  obtain ⟨y,g,f⟩ := SingleBlankLayer.last d.toScope (acts d.toScope v (base s d.a x)) r
    (pad (width s (inc s v)-1) (U s ⬝ a))
  exact f.trans (.ap (SingleTail.finish g) (.refl _))

end FrontierResearch.SingleZeroRepeat
