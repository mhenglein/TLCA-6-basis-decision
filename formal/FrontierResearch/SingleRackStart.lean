import FrontierResearch.SingleOneCriterion

/-! Fixed lists for a single leading copy, including both possible end letters. -/
namespace FrontierResearch.SingleRackStart
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleWordList (step go runW H)
open SingleOneLoad (enough)

theorem slot (h : s.m=1) (a b x : T 1) :
    Conv (U s ⬝ a ⬝ b ⬝ x) (app (b ⬝ a ⬝ spell a x s.w) (copies a (R s))) := by
  have v := step s a b x
  rw [slots,h] at v
  exact v

theorem stock (h : s.m=1) (w : Word) (p y : T 1) :
    ∃ l : Terms, l.length=load s w ∧ ∀ x,
      Conv (spell (U s ⬝ p) x w ⬝ y) (app x (p :: l)) := by
  induction w generalizing y with
  | start =>
    refine ⟨spell p y s.w :: copies p (R s),?_,fun x => slot h p x y⟩
    rw [List.length_cons,size,load,lefts,rights,Nat.one_mul]
    unfold R M;omega
  | L w ih =>
    obtain ⟨t,b,d⟩ := ih p
    refine ⟨t ++ spell p y s.w :: copies p (R s),?_,fun x => ?_⟩
    · rw [List.length_append,b,List.length_cons,size,load,load,lefts,rights,Nat.succ_mul]
      unfold M R;omega
    exact (slot h p _ y).trans (SingleList.take (d x) (spell p y s.w :: copies p (R s)))
  | D w ih =>
    obtain ⟨t,b,d⟩ := ih (U s ⬝ p)
    refine ⟨t ++ [y],?_,fun x => ?_⟩
    · rw [List.length_append,b];rfl
    exact SingleList.take (d x) [y]

theorem tail (h : s.m=1) (e : s.w = .L w) (p y : T 1) :
    ∃ l : Terms, l.length+R s=C s ∧ ∀ x,
      Conv (spell (U s ⬝ p) x s.w ⬝ y) (app x (l ++ spell p y s.w :: copies p (R s))) := by
  obtain ⟨t,b,d⟩ := stock h w p p
  refine ⟨p :: t,?_,fun x => ?_⟩
  · rw [List.length_cons,b,C,e,load,load,lefts,rights,Nat.succ_mul]
    unfold R M;omega
  have q : spell (U s ⬝ p) x s.w = U s ⬝ p ⬝ spell (U s ⬝ p) x w := by rw [e];rfl
  rw [q]
  exact (slot h p _ y).trans (SingleList.take (d x) (spell p y s.w :: copies p (R s)))

theorem bare (h : s.m=1) (e : s.w = .D (.L w)) (p : T 1) :
    ∃ t : Terms, t.length+1=C s ∧ ∀ x, Conv (spell (U s ⬝ p) x s.w) (app x (t ++ [p])) := by
  obtain ⟨l,b,d⟩ := stock h w p p
  let v := spell p (U s ⬝ p) s.w
  refine ⟨(p :: l) ++ v :: copies p s.r,?_,fun x => ?_⟩
  · rw [List.length_append,List.length_cons,b,List.length_cons,size,C,e]
    change load s w + 1 + (s.r+1) + 1 = load s (.L w)+1
    rw [load,load,lefts,rights,Nat.succ_mul]
    unfold M;omega
  have q : spell (U s ⬝ p) x s.w =
      U s ⬝ p ⬝ spell (U s ⬝ p) x w ⬝ (U s ⬝ p) := by rw [e];rfl
  rw [q,List.append_assoc,List.cons_append,List.cons_append,← SingleList.final]
  exact (slot h p _ _).trans (SingleList.take (d x) (v :: copies p (R s)))

theorem seed (h : s.m=1) (p q : T 1) :
    ∃ l : Terms, (p :: l).length = C s+B s ∧ Writes (H s p q) (p :: l) := by
  obtain ⟨t,b,d⟩ := stock h s.w p q
  let a := U s ⬝ p
  let r := spell q a s.w :: copies q (R s)
  refine ⟨(t ++ r) ++ copies a s.r,?_,fun x => ?_⟩
  · unfold r
    simp only [List.length_cons,List.length_append,size,b,C,B,M,R]
    omega
  have i := runW s a (U s ⬝ q) x
  rw [R,SingleList.first,app] at i
  exact i.trans (SingleList.take ((slot h q _ a).trans (SingleList.take (d x) r)) _)

end FrontierResearch.SingleRackStart
