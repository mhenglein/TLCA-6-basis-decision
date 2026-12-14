import FrontierResearch.SingleDualBase

/-! Compose transformations with one control per stage and keep the control list independent of the fresh input. -/
namespace FrontierResearch.SingleDualFlow
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleDualBase
open SingleWordList (H oldH runW)
open SingleLength (Added merge before)
open SingleSeries (old_pad)
open SingleSpot (Hit Last)
variable {w : Word} {a0 : Option Word}

def Coef (s : Spec) (p : T 1) (z : T 1) := z=k ∨ z=U s ∨ ∃ a, z=H s p a
def Valid (s : Spec) (p : T 1) (t : Terms) := ∀ x ∈ t, Coef s p x

def Flow (s : Spec) (p : T 1) (F : T 1 → T 1) :=
  ∀ {b}, Good s b → ∃ q t, Good s q ∧ Valid s p t ∧ ∀ x, Conv (q ⬝ x) (app (b ⬝ F x) t)

variable {A G : T 1 → T 1}

theorem join (a : Flow s p A) (b : Flow s p G) :
    Flow s p (fun x => G (A x)) := by
  intro v o
  obtain ⟨q,t,j,h,i⟩ := b o
  obtain ⟨y,l,f,u,g⟩ := a j
  refine ⟨_,t++l,f,?_,fun x => (g x).trans (SingleList.take (i _) _)⟩
  intro x e
  rcases List.mem_append.mp e with v|v
  · exact h _ v
  exact u _ v

theorem replace (a : Flow s p A) (q : ∀ x, Conv (A x) (G x)) : Flow s p G := by
  intro v o
  obtain ⟨y,t,f,u,g⟩ := a o
  exact ⟨_,_,f,u,fun x => (g x).trans (lift (.ap (.refl _) (q x)) _)⟩

theorem one (d : Case s) (o : Good s a) (h : Coef s p a) :
    Flow s p (fun x => spell a x s.w) := by
  intro v b
  exact ⟨_,[a],allowed o b,fun x e => (List.mem_singleton.mp e).symm ▸ h,
    fun x => SingleDualBase.run d _ _ _⟩

theorem padding (d : Case s) (p : T 1) (n : Nat) : Flow s p (pad n) := by
  induction n with
  | zero => exact fun o => ⟨_,[],o,(fun _ h => by cases h),fun _ => .refl _⟩
  | succ n ih =>
    apply replace (join ih (one d (old_k _) (.inl rfl)))
    exact fun x => padK d.b _

theorem sound (d : Case s) (o : Good s p) (v : Good s a) :
    Flow s p (fun x => spell (H s p a) x s.w) :=
  one d (oldH o v) (.inr (.inr ⟨a,rfl⟩))

theorem writeLast (d : Case s) (h : lastD s.w=false) (o : Good s p) (v : Good s a) :
    Flow s p (fun x => x ⬝ a) := by
  obtain ⟨q,e⟩ := endsL d h
  obtain ⟨t,j,w⟩ := fixed d p a
  let l := (p :: t) ++ [a]
  let f := H s p a
  obtain ⟨r,u,m⟩ := SingleWordList.lastE e f l
  have eq : (r ++ p :: t).length=cost s-1 := by
    have g : l.length=sizeH s := j
    rw [List.length_append,List.length_cons,List.length_cons,List.length_nil] at j
    rw [g] at m
    rw [List.length_append,List.length_cons,cost]
    omega
  apply replace (join (padding d p (cost s-1)) (sound d o v))
  intro x
  have j' := SingleWordList.read w (pad (cost s-1) x) s.w
  change Conv _ (app _ (emit f l s.w)) at j'
  rw [u,show r++l=(r++p::t)++[a] by unfold l;rw [List.append_assoc]] at j'
  exact j'.trans (skip _ eq [a])

theorem writePair (d : Case s) (h : lastD s.w=true) (o : Good s p) (v : Good s a) :
    Flow s p (fun x => x ⬝ a ⬝ H s p a) := by
  obtain ⟨q,e⟩ := endsD d h
  obtain ⟨t,j,w⟩ := fixed d p a
  let l := (p :: t) ++ [a]
  let f := H s p a
  let r := emit f l q ++ p :: t
  have u : emit f l s.w=r++[a,f] := by
    rw [e,emit,emit]
    unfold r l
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have eq : r.length=cost s-2 := by
    have g : l.length=sizeH s := j
    have k := sizeE f l s.w
    rw [u,List.length_append,List.length_cons,List.length_cons,List.length_nil,g] at k
    unfold cost J D
    omega
  apply replace (join (padding d p (cost s-2)) (sound d o v))
  intro x
  have j' := SingleWordList.read w (pad (cost s-2) x) s.w
  change Conv _ (app _ (emit f l s.w)) at j'
  rw [u] at j'
  exact j'.trans (skip _ eq [a,f])

end FrontierResearch.SingleDualFlow
