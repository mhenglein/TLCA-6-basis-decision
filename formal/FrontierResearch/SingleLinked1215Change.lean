import FrontierResearch.SingleLinked1215Layers

/-! Three possible actions at a blocked maximum, and the two left by a source. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleArity renaming trans → chase

/-- The uniform alternative consumes exactly the blocked first operand. -/
structure AlwaysK (p : Raw) (e s : List Raw) : Prop where
  same : e=s
  acts : Acts p .k
  dead : ¬ Live rule p
  form : KForm p

theorem kPair (p : AlwaysK a e s) (d : Acts b .k) (h : ¬Live rule b) (form : KForm b) :
    AlwaysK (.u ⋄ a ⋄ b) e s := by
  refine ⟨p.same,fun x => ?_,no_ap (no_ap noU p.dead) h,.pair p.form form⟩
  exact .more fire (chase (SingleSuffix.left (d _) _) (.more .k (p.acts _)))

/-- The blocked maximal pass without a source. In the new
alternative the triple of the selected operand acts uniformly as K. -/
theorem payThree (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (u : Pass rule p x (w::e) s i) (a : On rule x s m)
    (len : e.length=s.length) (wall : Wall t w) (clear : ¬Wall t (p ⋄ x ⋄ w)) :
    AlwaysK p e s ∨ LastZero x (p ⋄ x ⋄ w) e s ∨
      (Layers p ∧ Acts (R x) .k ∧ ¬Live rule (R x) ∧ KForm (R x)) := by
  induction i using Nat.strongRecOn generalizing p x w e s m with
  | ind i ih =>
    cases casesPass u with
    | step d g =>
      have f : Fold _ ( _ ⋄ x ⋄ w) e e 1 := .step (.left (.left d)) .here
      rcases ih _ (by omega) (by omega) g a len wall (fun bad => clear (foldWall f bad)) with h|h|⟨h,t⟩
      · exact .inl ⟨h.same,fun z => .more (.left d) (h.acts z),no_move d h.dead,.step d h.form⟩
      · exact .inr (.inl (carry f h))
      exact .inr (.inr ⟨layersBefore (fun _ => .more (.left d) .done) h,t⟩)
    | k => exact .inl ⟨rfl,fun _ => .done,noK,.k⟩
    | u => exact (clear (.u wall)).elim
    | one => apply False.elim;simp only [List.length_cons] at len;omega
    | @inner c d _ _ mid _ f j r g =>
      have h := (upper no (by omega) r (.right g a)).1
      simp only [List.length_cons] at h
      have l := (upper no (by omega) g a).1
      have top := (peaks no free).1 (by omega) r (.right g a)
        (by simp only [List.length_cons];omega)
      have bot := (peaks no free).1 (by omega) g a (by omega)
      have first : Fold (d ⋄ (c ⋄ x) ⋄ R x ⋄ w) (.u ⋄ c ⋄ d ⋄ x ⋄ w) e e 1 :=
        .step (.left fire) .here
      obtain ⟨l',rfl,firstPart⟩ := cancel no free (by omega) top bot a wall
        (fun bad => clear (foldWall first bad))
      have before := Fold.join first firstPart
      have safe : ¬Wall t (c ⋄ x ⋄ w) := fun bad => clear (foldWall before bad)
      rw [List.length_cons] at l h
      rcases ih _ (by omega) (by omega) g a (by omega) wall safe with ck|late|⟨layers,test,dead⟩
      · have plainD := plainOnPeak no free (by omega) r
          (by simp only [List.length_cons];omega) bot a
        have forbid := notPlainR (p:=c ⋄ x) (.inl (ck.acts x)) ⟨_,_,a⟩
        obtain ⟨_,_,op,acts,lc,prim,form⟩ := strongUniform no free (by omega) r
          (by simp only [List.length_cons];omega) bot a forbid
        rcases op with rfl|rfl
        · have eq := passesK prim
          cases eq
          exact .inl (kPair ck acts (plainDead plainD) (form rfl))
        cases casesPass prim with
        | step d => cases d
        | u test =>
          have ds := SingleSuffix.left (SingleSuffix.left (acts (c ⋄ x)) (R x)) w
          obtain ⟨_,shift⟩ := countPath (chase ds (.more fire .done)) e
          have way := Fold.join first shift
          have open' := fun bad => clear (foldWall way bad)
          have tail := ck.same
          rcases ih _ (by omega) (by omega) test (.left (.right g a)) (by omega)
              (Wall.arg wall) open' with k|late|⟨layers,test,_⟩
          · exact .inr (.inr ⟨.base ck.acts (fun _ => .more fire
              (SingleSuffix.left (acts _) _)),k.acts,k.dead,k.form⟩)
          · cases tail
            exact .inr (.inl (carry way (pursue late (chase (SingleSuffix.left (ck.acts x) _) (.more .k .done)))))
          exact (noLayersAfter (prepareR (pack (chase (SingleSuffix.left (ck.acts x) _) (.more .k .done)))) test layers).elim
      · exact .inr (.inl (carry before late))
      obtain ⟨_,fold⟩ := countPath (layersReturn layers test (Q (c ⋄ x))) s
      have forbid : ¬Plain (R (c ⋄ x)) := fun bad => plainDead bad ⟨_,_,foldOn fold a⟩
      obtain ⟨_,_,op,acts,_,_⟩ := uniform no free (by omega) r
        (by simp only [List.length_cons];omega) bot a forbid
      apply Or.inr
      apply Or.inr
      refine ⟨?_,test,dead⟩
      rcases op with rfl|rfl
      · exact layersBefore (fun _ => .more fire (chase (SingleSuffix.left (acts _) _) (.more .k .done))) layers
      exact .add layers (fun _ => .more fire (SingleSuffix.left (acts _) _))
    | endBlock f g =>
      have b := (upper no (by omega) f (along g a)).1
      rw [List.length_cons] at b
      have c := walkUpper no (by omega) g a
      have top := (peaks no free).1 (by omega) f (along g a)
        (by rw [List.length_cons];omega)
      have d := (press no free (by omega) top (along g a) wall).resolve_left
        (fun bad => clear (.step (.left fire) bad))
      exact .inr (.inl ⟨_,_,_,_,.step (.left fire) d,⟨_,_,g,by omega⟩,.done⟩)

/-- A maximal pass with a blocked operand either acts as K everywhere
or leaves an actual walk through a terminal triple. -/
theorem pay (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (u : Pass rule p x (w::e) s i) (a : On rule x s m)
    (len : e.length=s.length) (wall : Wall t w) (clear : ¬Wall t (p ⋄ x ⋄ w))
    (source : Source (p ⋄ x ⋄ w) e n) :
    AlwaysK p e s ∨ LastZero x (p ⋄ x ⋄ w) e s := by
  rcases payThree no free le u a len wall clear with k|late|⟨_,_,dead,_⟩
  · exact .inl k
  · exact .inr late
  have top := (peaks no free).1 (by omega) u a (by rw [List.length_cons,len])
  have fold := (press no free le top a wall).resolve_left clear
  exact (dead (sourceLive (moveSource source fold) a)).elim

end FrontierResearch.SingleLinked1215
