import FrontierResearch.SingleZeroStock

/-! Prescribe a finite prefix of an appender. At terminal L store one disposable operand as the next trigger. Choose the length before the entries. -/
namespace FrontierResearch.SingleZeroPrescribe
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good runW)
open SingleOneLoad (C)
open SingleBlankBase (Data low)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (cost)
open SingleWordList (oldH)
open SingleLine (Valid)
open SingleZeroStock (outer seed)
open SingleZeroCorrect (cut)

theorem prepend (v : Data s) (eL : s.w = .L w) (p : T 1) (h : Writes a (x :: l)) :
    ∃ r z, r.length = C s-1 ∧
      Writes (W s (U s ⬝ p) a) (r ++ z :: p :: (l ++ copies (U s ⬝ p) (R s))) := by
  obtain ⟨t,b,f⟩ := outer v.toScope w p x
  have i : cost (.L w) (R s)=C s := by rw [← SingleBlankTrigger.scale v.toScope,eL]
  rw [i] at b
  obtain ⟨r,z,rfl⟩ := SingleWordPrescribe.unsnoc (l := t) (by have := low v.toScope;omega)
  rw [List.length_append,List.length_cons,List.length_nil] at b
  refine ⟨r,z,by omega,fun u => ?_⟩
  have q : Conv (spell (U s ⬝ p) u s.w ⬝ x) (app u ((r++[z])++[p])) := by
    rw [eL];exact f _
  have m := (runW s (U s ⬝ p) a u).trans (SingleList.take ((h _).trans (SingleList.take q l)) _)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at m
  exact m

theorem reserve (v : Data s) (eL : s.w = .L w) (n : Nat) :
    ∃ i, ∀ l : Terms, l.length=n → Valid (row s) l →
      ∃ a z t, Good s a ∧ t.length=i ∧ Writes a (z :: (l ++ t)) := by
  induction n with
  | zero =>
    obtain ⟨_,t,_,w⟩ := seed v.toScope k k
    refine ⟨t.length,?_⟩
    intro l e _
    have eq := List.eq_nil_of_length_eq_zero e
    subst l
    exact ⟨_,_,_,oldH (old_k _) (old_k _),rfl,w⟩
  | succ n ih =>
    obtain ⟨i,m⟩ := ih
    obtain ⟨j,c⟩ := cut v (C s-1)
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
  obtain ⟨j,c⟩ := cut v 1
  refine ⟨i+j,fun l e o => ?_⟩
  obtain ⟨a,z,t,y,b,w⟩ := m l e o
  obtain ⟨q,r,d,h,g⟩ := c (l := [z]) (t := l ++ t) y w rfl
  exact ⟨q,t ++ r,d,by rw [List.length_append,b,h],by rw [List.append_assoc] at g;exact g⟩


theorem untriggered (v : Data s) (e : s.w = .D (.L w)) (n : Nat) :
    ∃ i, ∀ l : Terms, l.length=n → Valid (row s) l →
      ∃ a t, Good s a ∧ t.length=i ∧ Writes a (l ++ t) := by
  induction n with
  | zero =>
    obtain ⟨z,t,_,h⟩ := seed v.toScope k k
    refine ⟨(z :: t).length,?_⟩
    intro l g _
    have eq := List.eq_nil_of_length_eq_zero g
    subst l
    exact ⟨_,_,oldH (old_k _) (old_k _),rfl,h⟩
  | succ n ih =>
    obtain ⟨i,m⟩ := ih
    obtain ⟨j,c⟩ := cut v (C s-1)
    refine ⟨i+R s+j,?_⟩
    intro l g o
    cases l with
    | nil => contradiction
    | cons p l =>
      obtain ⟨a,t,y,b,h⟩ := m l (Nat.succ.inj g) (fun a u => o a (.tail _ u))
      obtain ⟨r,u,f⟩ := outer v.toScope w p (U s ⬝ p)
      have j' : cost (.L w) (R s)+1=C s := by
        rw [← SingleBlankTrigger.scale v.toScope,e]
        rfl
      have q : Writes (W s (U s ⬝ p) a) (r ++ p :: ((l ++ t) ++ copies (U s ⬝ p) (R s))) := by
        intro x
        have h' := h (spell (U s ⬝ p) x s.w)
        rw [e] at h'
        have start : Conv (a ⬝ spell (U s ⬝ p) x s.w) (app x ((r++[p])++(l++t))) := by
          rw [e]
          exact h'.trans (SingleList.take (f x) _)
        have z := (runW s (U s ⬝ p) a x).trans
          (SingleList.take start _)
        simp only [List.append_assoc,List.nil_append,List.cons_append] at z ⊢
        exact z
      obtain ⟨q,t',d,h',g'⟩ := c (allowed (old_ap (old_u _) (o _ (.head _))) y) q (by omega)
      refine ⟨q,(t ++ copies (U s ⬝ p) (R s)) ++ t',d,?_,?_⟩
      · rw [List.length_append,List.length_append,b,size,h']
      · simp only [List.append_assoc,List.cons_append] at g' ⊢
        exact g'

theorem prescribeBoth (d : Data s) (n : Nat) :
    ∃ i, ∀ l : Terms, l.length=n → Valid (row s) l →
      ∃ a t, Good s a ∧ t.length=i ∧ Writes a (l ++ t) := by
  rcases d.ending with ⟨_,e⟩ | ⟨_,e⟩
  · exact prescribe d e n
  exact untriggered d e n

def Fill (s : Spec) (n h : Nat) :=
  ∀ p : Nat → T 1, (∀ i, Good s (p i)) →
    ∃ a l, Good s a ∧ Writes a l ∧ l.length=h ∧ ∀ i, i<n → Hit l i (p i)

theorem fill (d : Data s) (n : Nat) : ∃ h, n ≤ h ∧ Fill s n h := by
  obtain ⟨i,f⟩ := prescribeBoth d n
  refine ⟨n+i,by omega,?_⟩
  intro p o
  obtain ⟨l,b,v,q⟩ := SingleRackConfig.program s n p o
  obtain ⟨a,t,k,u,w⟩ := f l b v
  exact ⟨a,l++t,k,w,by rw [List.length_append,b,u],fun i h => SingleSpot.right _ (q i h)⟩

end FrontierResearch.SingleZeroPrescribe
