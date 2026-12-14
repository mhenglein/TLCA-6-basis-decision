import FrontierResearch.SingleHot

/-! Without a leading copy, iterating a partially applied U delivers one hot operand and at least one copy of the stored coefficient. -/
namespace FrontierResearch.SingleHeat
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord SingleHot SingleYield
open SingleShape (Block)
open SingleDiagonal (iter)

variable {ts : List Block} {w : Word}
local notation "C" => rule [] w ts

structure Template (w : Word) (ts : List Block) (a z p : Raw) : Prop where
  acts : Preserves (rule [] w ts) z p
  whole : Strong (rule [] w ts) z (form p a w)
  part : ∀ x, Strong (rule [] w ts) z (form p (a ⋄ x) w)

variable {a p z : Raw}

theorem easy (u : Strong C z p) (a : Raw) : Template w ts a z p :=
  ⟨fun x _ => right u x,used u _ _,fun _ => used u _ _⟩

theorem call (q : Path C a .u) (x y v : Raw) :
    Path C (a ⋄ x ⋄ y ⋄ v) (stack (y ⋄ form x v w ⋄ x) (fill x ts)) :=
  SingleArity.trans (ap (ap (ap q x) y) v) (.more ((net [] w ts).move x y v) .done)

theorem preserves (q : Path C a .u) (p z : Raw) : Preserves C z (a ⋄ p) := by
  intro x u y v
  refine early (ap (call q p x y) v) ?_
  have r := stackHot u (form p y w :: p :: (fill p ts ++ [v])) (by simp)
  rw [stack,stack,stack_append] at r
  exact r

theorem iterated (q : Path C a .u) (v : Preserves C z p) (y x : Raw)
    (h : Strong C z (form p x w)) (j : Nat) :
    ∃ b l, Strong C z b ∧ Path C (iter (a ⋄ p) y (j+1) ⋄ x) (stack (y ⋄ b ⋄ p) l) := by
  induction j generalizing x with
  | zero => exact ⟨_,_,h,call q _ _ _⟩
  | succ i ih =>
    obtain ⟨b,l,e,f⟩ := ih (form p x w) (extend v _ h)
    refine ⟨b,l ++ (p :: fill p ts),e,?_⟩
    rw [stack_append]
    exact SingleArity.trans (call q p (iter (a ⋄ p) y (i+1)) x)
      (lift f (p :: fill p ts))

theorem expose (q : Path C a .u) (v : Preserves C z p) (h : Strong C z b) :
    Strong C z (a ⋄ b ⋄ p) := by
  intro x y
  refine early (ap (call q b p x) y) ?_
  have i := v _ (used h w x)
  have u := stackHot i (b :: (fill b ts ++ [y])) (by simp)
  rw [stack,stack_append] at u
  exact u

theorem up (q : Path C a .u) (g : HasD w) (v : Template w ts a z p) :
    Template w ts a z (a ⋄ p) := by
  have i := preserves q p z
  refine ⟨i,firstD i g ?_,fun x => firstD i g ?_⟩
  · intro j
    obtain ⟨b,l,h,r⟩ := iterated q v.acts a (a ⋄ p) (v.part p) j
    exact SingleHot.begin (add (expose q v.acts h) l) r
  · intro j
    obtain ⟨b,l,h,r⟩ := iterated q v.acts (a ⋄ x) (a ⋄ p) (v.part p) j
    exact SingleHot.begin (add (SingleHot.begin (add (right (right h _) _) _) (call q x b p)) l) r

theorem double (q : Path C a .u) (v : Template w ts a z p)
    (b : Strong C z (form p x w)) : Strong C z (a ⋄ p ⋄ a ⋄ x) :=
  SingleHot.begin (add (expose q v.acts b) _) (call q p a x)

theorem pair (q : Path C a .u) (v : Template w ts a z p) : Template w ts a z (a ⋄ p ⋄ a) := by
  have i : Preserves C z (a ⋄ p ⋄ a) := fun _ h => double q v (extend v.acts _ h)
  exact ⟨i,forward i (double q v v.whole) w,fun x => forward i (double q v (v.part x)) w⟩

def Holds (w : Word) (ts : List Block) (a z p : Raw) :=
  Template w ts a z p ∧ Template w ts a z (p ⋄ a) ∧ Strong (rule [] w ts) z (p ⋄ a ⋄ a)

theorem block (q : Path C a .u) (g : HasD w) (v : Template w ts a z p) :
    Holds w ts a z (a ⋄ p) :=
  ⟨up q g v,pair q v,double q v v.whole⟩

theorem holds (q : Path C a .u) (g : HasD w) (z : Raw) (d : Word) :
    Holds w ts a z (form a z d) := by
  induction d with
  | start => exact block q g (easy (init _ _) a)
  | L d ih => exact block q g ih.1
  | D d ih => exact ⟨ih.2.1,easy ih.2.2 _,right ih.2.2 _⟩

theorem hidden (g : HasD w) (d : Word) :
    SingleBare.Dead (rule [] w []) (form .u X d ⋄ .u ⋄ .u) := by
  have hot := (holds (ts := []) (a := .u) .done g X d).2.2
  induction d with
  | start =>
    exact SingleHot.bare hot ⟨_,.u2,call (ts := []) (w := w) .done X .u .u⟩
  | L d _ =>
    exact SingleHot.bare hot ⟨_,.u2,call (ts := []) (w := w) .done (form .u X d) .u .u⟩
  | D d ih =>
    exact SingleBare.extend _ (ih (holds (ts := []) (a := .u) .done g X d).2.2)

theorem zero (b : SingleBare.Bad w) :
    ¬ Complete (LastBlock.basis (rule [] w [])) :=
  SingleNaked.blocked [] [] w b (SingleClash.cold (net [] w [])
    (fun d l _ => hidden (hasD b) d l) (SingleClash.forced b))

end FrontierResearch.SingleHeat
