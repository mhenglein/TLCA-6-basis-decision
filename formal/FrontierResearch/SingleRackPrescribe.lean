import FrontierResearch.SingleRackCut
import FrontierResearch.SingleWordPrescribe

/-! Prefix programming on both end letters, with a dummy needed only at terminal L. -/
namespace FrontierResearch.SingleRackPrescribe
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleWordList (runW oldH)
open SingleOneGain (large)
open SingleWordPrescribe (unsnoc)
open SingleLine (Valid)
open SingleRackStart (tail seed bare)
open SingleRackCut (cut)
variable {w : Word}

theorem prepend (v : Data s) (eL : s.w = .L w) (p : T 1) (h : Writes a (x :: l)) :
    ∃ r z, r.length = C s-1 ∧
      Writes (W s (U s ⬝ p) a) (r ++ z :: p :: (l ++ copies (U s ⬝ p) (R s))) := by
  obtain ⟨b,d,e⟩ := tail v.one eL p x
  let z := spell p x s.w
  have length : (b ++ z :: copies p s.r).length = C s := by
    rw [List.length_append,List.length_cons,size]
    unfold R at d
    omega
  obtain ⟨r,y,g⟩ := unsnoc (l := b ++ z :: copies p s.r) (by have := large v; omega)
  rw [g,List.length_append,List.length_cons,List.length_nil] at length
  refine ⟨r,y,by omega,fun u => ?_⟩
  have m := e u
  change Conv _ (app u (b ++ z :: copies p (s.r+1))) at m
  rw [SingleList.final,← List.cons_append,← List.append_assoc,g,
    List.append_assoc,List.singleton_append] at m
  have q := SingleList.take m l
  have f := (runW s (U s ⬝ p) a u).trans (SingleList.take ((h _).trans q) _)
  simp only [List.append_assoc,List.cons_append] at f
  exact f

theorem reserve (v : Data s) (eL : s.w = .L w) (n : Nat) :
    ∃ i, ∀ l : Terms, l.length=n → Valid (row s) l →
      ∃ a z t, Good s a ∧ t.length=i ∧ Writes a (z :: (l ++ t)) := by
  induction n with
  | zero =>
    obtain ⟨t,_,w⟩ := seed v.one k k
    refine ⟨t.length,?_⟩
    intro l e _
    have eq := List.eq_nil_of_length_eq_zero e
    subst l
    exact ⟨_,_,_,oldH (old_k _) (old_k _),rfl,w⟩
  | succ n ih =>
    obtain ⟨i,m⟩ := ih
    obtain ⟨j,c⟩ := cut v (C s-1) (by have := large v;omega)
    refine ⟨i+R s+j,?_⟩
    intro l e o
    cases l with
    | nil => contradiction
    | cons p l =>
      obtain ⟨a,x,t,y,b,w⟩ := m l (Nat.succ.inj e) (fun a h => o a (.tail _ h))
      obtain ⟨r,z,u,f⟩ := prepend v eL p w
      obtain ⟨q,t',d,h,g⟩ := c (allowed (old_ap (old_u _) (o _ (.head _))) y) f u
      refine ⟨q,z,(t ++ copies (U s ⬝ p) (R s)) ++ t',d,?_,?_⟩
      · rw [List.length_append,List.length_append,b,size,h]
      · simp only [List.append_assoc,List.cons_append] at g ⊢
        exact g

theorem prescribe (v : Data s) (eL : s.w = .L w) (n : Nat) :
    ∃ i, ∀ l : Terms, l.length=n → Valid (row s) l →
      ∃ a t, Good s a ∧ t.length=i ∧ Writes a (l ++ t) := by
  obtain ⟨i,m⟩ := reserve v eL n
  obtain ⟨j,c⟩ := cut v 1 (Nat.le_refl _)
  refine ⟨i+j,fun l e o => ?_⟩
  obtain ⟨a,z,t,y,b,w⟩ := m l e o
  obtain ⟨q,r,d,h,g⟩ := c (l := [z]) (t := l ++ t) y w rfl
  exact ⟨q,t ++ r,d,by rw [List.length_append,b,h],by rw [List.append_assoc] at g;exact g⟩


theorem untriggered (v : Data s) (e : s.w = .D (.L w)) (n : Nat) :
    ∃ i, ∀ l : Terms, l.length=n → Valid (row s) l →
      ∃ a t, Good s a ∧ t.length=i ∧ Writes a (l ++ t) := by
  induction n with
  | zero =>
    obtain ⟨t,_,h⟩ := seed v.one k k
    refine ⟨(k :: t).length,?_⟩
    intro l g _
    have eq := List.eq_nil_of_length_eq_zero g
    subst l
    exact ⟨_,_,oldH (old_k _) (old_k _),rfl,h⟩
  | succ n ih =>
    obtain ⟨i,m⟩ := ih
    obtain ⟨j,c⟩ := cut v (C s-1) (by have := large v;omega)
    refine ⟨i+R s+j,?_⟩
    intro l g o
    cases l with
    | nil => contradiction
    | cons p l =>
      obtain ⟨a,t,y,b,h⟩ := m l (Nat.succ.inj g) (fun a u => o a (.tail _ u))
      obtain ⟨r,u,f⟩ := bare v.one e p
      have q : Writes (W s (U s ⬝ p) a) (r ++ p :: ((l ++ t) ++ copies (U s ⬝ p) (R s))) := by
        intro x
        have z := (runW s (U s ⬝ p) a x).trans
          (SingleList.take ((h _).trans (SingleList.take (f x) _)) _)
        simp only [List.append_assoc,List.nil_append,List.cons_append] at z ⊢
        exact z
      obtain ⟨q,t',d,h',g'⟩ := c (allowed (old_ap (old_u _) (o _ (.head _))) y) q (by omega)
      refine ⟨q,(t ++ copies (U s ⬝ p) (R s)) ++ t',d,?_,?_⟩
      · rw [List.length_append,List.length_append,b,size,h']
      · simp only [List.append_assoc,List.cons_append] at g' ⊢
        exact g'

end FrontierResearch.SingleRackPrescribe
