import FrontierResearch.SingleWordCut

/-! Any finite list of old terms can be prescribed at the beginning of a fixed appender. Its total length can be chosen before the values of the terms are known. -/
namespace FrontierResearch.SingleWordPrescribe
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWordPhase
open SingleLine (Valid)
variable {s : Spec} {a p x : T 1} {l t : Terms}

theorem unsnoc (h : 1 ≤ l.length) : ∃ t x, l = t ++ [x] := by
  obtain ⟨x,t,e⟩ := SingleDeck.nonempty (l := l.reverse) (by rw [List.length_reverse];exact h)
  have g := congrArg List.reverse e
  rw [List.reverse_reverse,List.reverse_cons] at g
  exact ⟨_,_,g⟩

theorem prepend (v : Setup s) (p : T 1) (h : Writes a (x :: l)) :
    ∃ r z, r.length = C s-2 ∧
      Writes (W s (U s ⬝ p) a) (r ++ z :: p :: (l ++ copies (U s ⬝ p) (R s))) := by
  obtain ⟨b,d,e⟩ := endStock v.wide (show s.w = .L _ from v.ends) p x
  let z := spell p x s.w
  have length : (b ++ z :: copies p s.r).length+1 = C s := by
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

theorem reserve (v : Setup s) (n : Nat) :
    ∃ i, ∀ l : Terms, l.length=n → Valid (row s) l →
      ∃ a z t, Good s a ∧ t.length=i ∧ Writes a (z :: (l ++ t)) := by
  induction n with
  | zero =>
    obtain ⟨t,_,w⟩ := writesH v.wide k k
    refine ⟨(k :: t).length,?_⟩
    intro l e _
    have eq := List.eq_nil_of_length_eq_zero e
    subst l
    exact ⟨_,_,_,oldH (old_k _) (old_k _),rfl,w⟩
  | succ n ih =>
    obtain ⟨i,m⟩ := ih
    obtain ⟨j,c⟩ := SingleWordCut.cut v (C s-2) (by have := large v;omega)
    refine ⟨i+R s+j,?_⟩
    intro l e o
    cases l with
    | nil => contradiction
    | cons p l =>
      obtain ⟨a,x,t,y,b,w⟩ := m l (Nat.succ.inj e) (fun a h => o a (.tail _ h))
      obtain ⟨r,z,u,f⟩ := prepend v p w
      obtain ⟨q,t',d,h,g⟩ := c (allowed (old_ap (old_u _) (o _ (.head _))) y) f u
      refine ⟨q,z,(t ++ copies (U s ⬝ p) (R s)) ++ t',d,?_,?_⟩
      · rw [List.length_append,List.length_append,b,size,h]
      · simp only [List.append_assoc,List.cons_append] at g ⊢
        exact g

theorem prescribe (v : Setup s) (n : Nat) :
    ∃ i, ∀ l : Terms, l.length=n → Valid (row s) l →
      ∃ a t, Good s a ∧ t.length=i ∧ Writes a (l ++ t) := by
  obtain ⟨i,m⟩ := reserve v n
  obtain ⟨j,c⟩ := SingleWordCut.cut v 1 (Nat.le_refl _)
  refine ⟨i+j,fun l e o => ?_⟩
  obtain ⟨a,z,t,y,b,w⟩ := m l e o
  obtain ⟨q,r,d,h,g⟩ := c (l := [z]) (t := l ++ t) y w rfl
  exact ⟨q,t ++ r,d,by rw [List.length_append,b,h],by rw [List.append_assoc] at g;exact g⟩

end FrontierResearch.SingleWordPrescribe
