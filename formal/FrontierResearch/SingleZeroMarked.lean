import FrontierResearch.SingleZeroMark

/-! Make the prescribed list appear before the second-position marker. The same placement works for all three terminal LD startups. -/
namespace FrontierResearch.SingleZeroMarked
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good emit sizeE)
open SingleBlankBase (Layers Scope Data eval)
open SingleLength (before)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleOneTail (base)
open SingleBlankLayer (inc)
variable {v : Layers}
open SingleBlankTrigger (fire)
open SingleZeroFrame (Frame Mode payload)
variable {b : Frame s}
open SingleZeroResponse (Sends)
open SingleMany (more)
open SingleZeroMark (Has child get has)

def value (d : Data s) (v : Layers) (x : T 1) := eval s (base s d.a x) v

def F (s : Spec) (a y : T 1) : T 1 := U s ⬝ a ⬝ y

theorem emitList (c : Scope s) (g : Has p y q) (h : Writes a l) (x : T 1) :
    ∃ u t, t.length=q-1+s.r ∧
      Conv (F s a p ⬝ x) (app x (emit a l s.w ++ u :: y :: t)) := by
  let z := spell a x s.w
  have i := fire c a p x
  rw [R,SingleMany.first] at i
  obtain ⟨u,r⟩ := g z a
  obtain ⟨t,b,v⟩ := unpack (before (more r a s.r) i)
  refine ⟨u,t,b,?_⟩
  rw [append,app,app]
  exact v.trans (lift (.ap (.ap (SingleWordList.read h x s.w) (.refl _)) (.refl _)) _)

theorem choose (d : Data s) (v : Layers) (m : Mode s n) :
    ∃ (b : Frame s) (a : T 1), b.n=n ∧ Good s a ∧ ∀ x, Sends b x (F s a (value d v x)) := by
  obtain ⟨q,e,k⟩ := SingleZeroFrame.sizeOfMode d m
  let i := J s*q.h+D s
  have r : q.h ≤ i := Nat.le_trans (Nat.le_mul_of_pos_left _ (positive _)) (Nat.le_add_right _ _)
  have m := SingleZeroMark.large d.toScope v
  have j := d.r
  let b : Frame s := ⟨q,i+inc s v+R s,i+1,by omega,by omega,child v⟩
  have p (x : T 1) : payload b x=get s v (base s d.a x) := by
    unfold payload SingleZeroMark.get
    change (match child v with
      | none => base s q.d.a x
      | some v => eval s (base s q.d.a x) v) = _
    rw [e]
    cases child v <;> rfl
  obtain ⟨a,l,o,h,u,g⟩ := SingleZeroList.choose b
  refine ⟨b,a,k,o,?_⟩
  intro x y
  obtain ⟨z,t,f,w⟩ := emitList d.toScope (has d.toScope v (base s d.a x)) h y
  rw [← p x] at w
  have len : (emit a l s.w).length=i := by rw [sizeE,u];rfl
  refine ⟨_,w,?_,?_,?_⟩
  · rw [List.length_append,len,List.length_cons,List.length_cons,f]
    change _ = i+inc s v+R s
    unfold R at *;omega
  · obtain ⟨y,z⟩ := SingleWordList.firstE a l s.w
    rw [z]
    exact SingleZeroList.right (SingleZeroList.right g _) _
  exact SingleSpot.left _ (SingleSpot.following _ (SingleSpot.head _ _))
    (by rw [len])

end FrontierResearch.SingleZeroMarked
