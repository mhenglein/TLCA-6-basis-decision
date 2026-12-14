import FrontierResearch.SingleZeroRun

/-! Terminal L startup. The first copy of the payload follows all k emitted lists and the argument passed to the payload. -/
namespace FrontierResearch.SingleZeroLeft
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (emit sizeE)
open SingleBlankBase (Layers Scope Data eval)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (cost)
open SingleOneTail (base)
variable {v : Layers}
open SingleBlankTrigger (fire)
open SingleZeroFlow (stage combine)
open SingleZeroFrame (Frame payload)
variable {b : Frame s}
open SingleZeroAction (Ready)
open SingleZeroCorrect (correct)
open SingleZeroRun (supply)

def pre (s : Spec) (h i : Nat) := (i+1)*(J s*h+D s)
def len (s : Spec) (h i : Nat) := pre s h i+(1+R s)+(i*R s+s.r)

theorem frame (d : Data s) (e : s.w=.L w) (i : Nat) :
    ∃ b : Frame s, b.N=len s b.h i ∧ b.u=pre s b.h i+1 ∧
      ∀ x : T 1, spell (U s) x s.w=U s ⬝ payload b x := by
  obtain ⟨q,g,_⟩ := SingleZeroFrame.sizeOfMode d (n := 0) (.inl rfl)
  obtain ⟨v,h⟩ := SingleZeroRun.layers d e
  have m : q.h ≤ pre s q.h i+1 := by
    have a := Nat.le_mul_of_pos_left q.h (show 0 < J s from positive _)
    unfold pre;rw [Nat.succ_mul];omega
  have u : pre s q.h i+1+2 ≤ len s q.h i := by have := d.r;unfold len;omega
  let b : Frame s := ⟨q,len s q.h i,pre s q.h i+1,m,u,v⟩
  refine ⟨b,rfl,rfl,fun x => ?_⟩
  unfold payload
  change _ = U s ⬝ (match v with
    | none => base s q.d.a x
    | some v => eval s (base s q.d.a x) v)
  rw [g]
  exact h x

theorem list (c : Scope s) (x z : T 1) (a : T 1) (i : Nat) (t : Terms) :
    Conv (app (U s ⬝ x ⬝ app z t) (copies a ((i+1)*R s)))
      (app z ((t++(spell x a s.w :: copies x (R s)))++copies a (i*R s+s.r))) := by
  rw [Nat.succ_mul,show i*R s+R s=i*R s+s.r+1 by unfold R;omega,SingleList.first,app]
  have v := fire c x (app z t) a
  rw [← repeated] at v
  rw [append,append,app]
  exact lift v _

theorem ready (d : Data s) (e : s.w=.L w) : ∃ b : Frame s, Ready b := by
  obtain ⟨u,i,m⟩ := SingleZeroRun.suffix d e
  obtain ⟨b,n,h,r⟩ := frame d e i
  obtain ⟨a,l,o,y,t,j⟩ := SingleZeroList.choose b
  obtain ⟨A,g,p⟩ := correct d (cost u (R s)+1)
  let T := blocks (emit a l s.w) (i+1)
  have z : T.length=pre s b.h i := by rw [SingleList.width,sizeE,t];rfl
  have q := combine (combine ⟨_,stage s⟩ g) ⟨_,SingleZeroFlow.partialU o⟩
  refine ⟨b,_,q,?_⟩
  intro x k
  let X := payload b x
  let f := spell X a s.w :: copies X (R s)
  refine ⟨(T++f)++copies a (i*R s+s.r),?_,?_,?_,?_⟩
  · have v := supply d.toScope p y (i+1) (U s ⬝ X) k
    change Conv (spell (U s ⬝ a) (A (spell (U s) x s.w)) s.w ⬝ k) _
    rw [r x,m]
    exact v.trans (list d.toScope X k a i T)
  · rw [List.length_append,List.length_append,z,size,n,len]
    unfold f
    rw [List.length_cons,size,Nat.add_comm (R s) 1]
  · apply SingleZeroList.right
    apply SingleZeroList.right
    unfold T
    rw [front]
    obtain ⟨t,q⟩ := SingleWordList.firstE a l s.w
    rw [q]
    exact SingleZeroList.right (SingleZeroList.right j t) _
  exact SingleSpot.right _ (SingleSpot.left T
    (SingleSpot.following _ (SingleSpot.constant X (Nat.succ_pos _ : 0<R s))) (by rw [h,z]))

end FrontierResearch.SingleZeroLeft
