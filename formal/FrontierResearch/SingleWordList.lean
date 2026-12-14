import FrontierResearch.SingleWordOpen
import FrontierResearch.SingleSpot

/-! Operate on concrete lists of operands. Track all occurrences in a word in their original order and retain the last complete list. -/
namespace FrontierResearch.SingleWordList
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordLoad (load finish)
open SingleWordStock (U)
open SingleSpot (Hit Last)
variable {s : Spec} {a b x : T 1} {w : Word} {l : Terms}

abbrev Good (s : Spec) := Old (n := 0) (row s)
def C (s : Spec) := load s s.w+1
def B (s : Spec) := M s+R s
def slots (s : Spec) (a x : T 1) := copies a s.m ++ spell a x s.w :: copies a (R s)

theorem three (h : 2 ≤ s.m) : 3 ≤ M s := by unfold M; omega

theorem len (s : Spec) (a x : T 1) : (slots s a x).length = M s+1 := by
  rw [slots,List.length_append,size,List.length_cons,size,M,R];omega

theorem last (s : Spec) (a x : T 1) : Last (slots s a x) a :=
  SingleSpot.keep _ (SingleSpot.keepOne _ (SingleSpot.many _ (Nat.succ_pos _)))

theorem start (h : 2 ≤ s.m) (a x : T 1) :
    slots s a x = a :: a :: (copies a (s.m-2) ++ spell a x s.w :: copies a (R s)) := by
  rw [slots,SingleDeck.both _ h,List.cons_append,List.cons_append]

theorem step (s : Spec) (a b x : T 1) :
    Conv (U s ⬝ a ⬝ b ⬝ x) (app b (slots s a x)) := by
  rw [slots,append,repeated,app,repeated]
  exact act s a b x

theorem go (s : Spec) (a b x : T 1) (l : Terms) :
    Conv (app (U s ⬝ a) (b :: x :: l)) (app b (slots s a x ++ l)) :=
  SingleList.take (step s a b x) l

theorem runW (s : Spec) (a b x : T 1) :
    Conv (W s a b ⬝ x) (app (b ⬝ spell a x s.w) (copies a (R s))) := by
  rw [repeated]
  exact run _ _ _ _

def emit (a : T 1) (l : Terms) : Word → Terms
  | .start => l
  | .L w => emit a l w ++ l
  | .D w => emit a l w ++ [a]

theorem sizeE (a : T 1) (l : Terms) (w : Word) :
    (emit a l w).length = lefts w*l.length+rights w := by
  induction w with
  | start => rw [emit,lefts,rights,Nat.one_mul,Nat.add_zero]
  | L w ih => rw [emit,lefts,rights,List.length_append,ih,Nat.succ_mul];omega
  | D w ih => rw [emit,lefts,rights,List.length_append,ih];rfl

theorem read (v : Writes a l) (x : T 1) (w : Word) :
    Conv (spell a x w) (app x (emit a l w)) := by
  induction w with
  | start => exact v _
  | L w ih =>
    rw [emit,append]
    exact (v _).trans (lift ih _)
  | D w ih =>
    rw [emit,append]
    exact .ap ih (.refl _)

theorem firstE (a : T 1) (l : Terms) (w : Word) : ∃ t, emit a l w = l ++ t := by
  induction w with
  | start => exact ⟨[],(List.append_nil _).symm⟩
  | L w ih | D w ih =>
    obtain ⟨t,h⟩ := ih
    rw [emit,h,List.append_assoc]
    exact ⟨_,rfl⟩

theorem lastE (e : s.w = .L w) (a : T 1) (l : Terms) :
    ∃ t, emit a l s.w = t ++ l ∧ t.length+l.length = J s*l.length+D s := by
  rw [e,emit]
  refine ⟨_,rfl,?_⟩
  rw [J,D,e,lefts,rights,sizeE,Nat.succ_mul];omega

theorem stock (h : 2 ≤ s.m) (p y : T 1) (w : Word) :
    ∃ t : Terms, t.length+2=load s w+1 ∧
      ∀ x, Conv (spell (U s ⬝ p) x w ⬝ y) (app x (p :: p :: t)) := by
  induction w generalizing y with
  | start =>
    have b := len s p y
    rw [start h,List.length_cons,List.length_cons] at b
    refine ⟨copies p (s.m-2) ++ spell p y s.w :: copies p (R s),?_,fun x => ?_⟩
    · rw [load,lefts,rights,Nat.one_mul];omega
    have g := step s p x y
    rw [start h] at g
    exact g
  | L w ih =>
    obtain ⟨t,u,v⟩ := ih p
    have b := len s p y
    rw [start h,List.length_cons,List.length_cons] at b
    refine ⟨t ++ p :: (copies p (s.m-2) ++ spell p y s.w :: copies p (R s)),?_,fun x => ?_⟩
    · rw [List.length_append,List.length_cons,load,lefts,rights,Nat.succ_mul]
      unfold load at u
      omega
    have g := step s p (spell (U s ⬝ p) x w) y
    rw [start h,app] at g
    exact g.trans (SingleList.take (v _) _)
  | D w ih =>
    obtain ⟨t,u,v⟩ := ih (U s ⬝ p)
    refine ⟨t ++ [y],?_,fun x => ?_⟩
    · rw [List.length_append,List.length_cons,List.length_nil,load,lefts,rights]
      unfold load at u
      omega
    exact SingleList.take (v x) [y]

theorem endStock (h : 2 ≤ s.m) (e : s.w = .L w) (p y : T 1) :
    ∃ l : Terms, l.length+R s+1=C s ∧
      ∀ x, Conv (spell (U s ⬝ p) x s.w ⬝ y)
        (app x (l ++ spell p y s.w :: copies p (R s))) := by
  obtain ⟨t,u,v⟩ := stock h p p w
  refine ⟨(p :: p :: t) ++ copies p (s.m-1),?_,fun x => ?_⟩
  · rw [List.length_append,List.length_cons,List.length_cons,size,C,e,load,lefts,rights,Nat.succ_mul]
    unfold load at u
    unfold M at u ⊢
    unfold R
    omega
  have f : spell (U s ⬝ p) x s.w = U s ⬝ p ⬝ spell (U s ⬝ p) x w := by rw [e];rfl
  rw [f,List.append_assoc]
  have g := step s p (spell (U s ⬝ p) x w) y
  rw [slots,SingleDeck.once _ (show 1 ≤ s.m by omega),List.cons_append,app] at g
  exact g.trans (SingleList.take (v _) _)

def H (s : Spec) (p q : T 1) := W s (U s ⬝ p) (U s ⬝ q)
def width (s : Spec) := C s+B s-1

theorem oldH {p q} (a : Good s p) (b : Good s q) : Good s (H s p q) :=
  allowed (old_ap (old_u _) a) (old_ap (old_u _) b)

theorem writesH (h : 2 ≤ s.m) (p q : T 1) :
    ∃ l : Terms, (p :: p :: l).length = width s ∧ Writes (H s p q) (p :: p :: l) := by
  obtain ⟨t,b,v⟩ := stock h p q s.w
  let a := U s ⬝ p
  let r := copies q (s.m-1) ++ spell q a s.w :: copies q (R s)
  refine ⟨(t ++ r) ++ copies a s.r,?_,fun x => ?_⟩
  · unfold r
    simp only [List.length_cons,List.length_append,size,width,C,B,M,R];omega
  have i := runW s a (U s ⬝ q) x
  rw [R,SingleList.first,app] at i
  have j := step s q (spell a x s.w) a
  rw [slots,SingleDeck.once _ (show 1 ≤ s.m by omega),List.cons_append,app] at j
  exact i.trans (SingleList.take (j.trans (SingleList.take (v x) r)) _)

end FrontierResearch.SingleWordList
