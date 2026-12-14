import FrontierResearch.SingleZeroCorrect

/-! Lists produced by a partial U on a fixed trigger are independent of the input. At a final LD the last D supplies that trigger. -/
namespace FrontierResearch.SingleZeroStock
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (runW)
open SingleOneLoad (C)
open SingleBlankBase (Scope)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (cost)
open SingleWordList (slots H)
open SingleBlankTrigger (scale)
open SingleBlankBase (noLead)

theorem stock (c : Scope s) (p y : T 1) (w : Word) :
    ∃ t, t.length=cost w (R s)+1 ∧
      ∀ x, Conv (spell (U s ⬝ p) x w ⬝ y) (app x t) := by
  induction w generalizing y with
  | start =>
    refine ⟨slots s p y,?_,fun x => SingleWordList.step s p x y⟩
    rw [SingleWordList.len,noLead c,cost,lefts,rights,Nat.one_mul,Nat.add_zero]
  | L w ih =>
    obtain ⟨t,b,f⟩ := ih (spell p y s.w)
    refine ⟨t ++ copies p (R s),?_,fun x => ?_⟩
    · rw [List.length_append,b,size,cost,cost,lefts,rights,Nat.succ_mul];omega
    have g := SingleWordList.step s p (spell (U s ⬝ p) x w) y
    rw [slots,c.m,show copies p 0=[] by rfl,List.nil_append,app] at g
    exact g.trans (SingleList.take (f x) _)
  | D w ih =>
    obtain ⟨t,b,f⟩ := ih (U s ⬝ p)
    refine ⟨t++[y],?_,fun x => SingleList.take (f x) [y]⟩
    rw [List.length_append,b,List.length_cons,List.length_nil,cost,cost,lefts,rights];omega

theorem outer (c : Scope s) (w : Word) (p y : T 1) :
    ∃ t, t.length=cost (.L w) (R s) ∧
      ∀ x, Conv (spell (U s ⬝ p) x (.L w) ⬝ y) (app x (t++[p])) := by
  obtain ⟨t,b,f⟩ := stock c p (spell p y s.w) w
  refine ⟨t++copies p s.r,?_,fun x => ?_⟩
  · rw [List.length_append,b,size,cost,cost,lefts,rights,Nat.succ_mul]
    unfold R;omega
  have g := SingleWordList.step s p (spell (U s ⬝ p) x w) y
  rw [slots,c.m,show copies p 0=[] by rfl,List.nil_append,app,R,SingleList.final] at g
  rw [List.append_assoc]
  exact g.trans (SingleList.take (f x) _)

theorem seed (c : Scope s) (p q : T 1) :
    ∃ z t, (z :: t).length=C s+2*R s ∧ Writes (H s p q) (z::t) := by
  let a := U s (n := 1) ⬝ p
  obtain ⟨t,b,f⟩ := stock c p (spell q a s.w) s.w
  rw [scale c] at b
  obtain ⟨z,l,rfl⟩ := SingleDeck.nonempty (l := t) (by omega)
  refine ⟨z, (l ++ copies q (R s)) ++ copies a s.r,?_,fun x => ?_⟩
  · rw [List.length_cons] at b
    rw [List.length_cons,List.length_append,List.length_append,size,size]
    unfold R;omega
  have g := runW s a (U s ⬝ q) x
  rw [R,SingleList.first,app] at g
  have r := SingleWordList.step s q (spell a x s.w) a
  rw [slots,c.m,show copies q 0=[] by rfl,List.nil_append,app] at r
  exact g.trans (SingleList.take (r.trans (SingleList.take (f x) _)) _)

end FrontierResearch.SingleZeroStock
