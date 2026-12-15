import FrontierResearch.SingleLinked1215External

/-! An activation cost simulation for a constant receiver. No η rule is used. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- The switch removes U x z only when the application of that
switch to any argument head-reduces to x on the same argument. -/
inductive Shorten : Raw → Raw → Prop
  | k : Shorten .k .k
  | u : Shorten .u .u
  | name (i : V 2) : Shorten (.name i) (.name i)
  | pair {p q x y : Raw} : Shorten p q → Shorten x y → Shorten (p ⋄ x) (q ⋄ y)
  | drop {x z : Raw} : Acts z .k → Shorten (.u ⋄ x ⋄ z) x

theorem hold (p : Raw) : Shorten p p := by
  induction p with
  | k => exact .k
  | u => exact .u
  | name => exact .name _
  | ap _ _ a b => exact .pair a b

theorem shorterStep (d : Step rule p q) (h : Shorten p v) :
    (∃ y, Step rule v y ∧ Shorten q y) ∨ (∃ y, Path rule q y ∧ Shorten y v) := by
  induction d generalizing v with
  | left d ih =>
    cases h with
    | drop => exact (nu d).elim
    | pair a b =>
      rcases ih a with ⟨_,s,sim⟩|⟨_,s,sim⟩
      · exact .inl ⟨_,.left s,.pair sim b⟩
      exact .inr ⟨_,SingleSuffix.left s _,.pair sim b⟩
  | k =>
    cases h with
    | pair a _ =>
      cases a with
      | pair tag b => cases tag; exact .inl ⟨_,.k,b⟩
  | @u a b z =>
    cases h with
    | pair f g =>
      cases f with
      | drop act =>
        exact .inr ⟨_,SingleArity.trans (SingleSuffix.left (act (a ⋄ z)) _)
          (.more .k .done),.pair (hold _) g⟩
      | pair l y =>
        cases l with
        | pair tag x =>
          cases tag
          exact .inl ⟨_,fire,.pair (.pair y (.pair x g)) (.pair g (.pair g g))⟩

theorem shorterOn (g : Shorten p q) (a : On rule p [] n) :
    ∃ k, k≤n ∧ On rule q [] k := by
  induction n using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    rcases activeStep a with rfl|⟨_,d⟩
    · cases g;exact ⟨_,Nat.le_refl _,a⟩
    obtain ⟨_,rfl,b⟩ := take d a
    rcases shorterStep d g with ⟨_,s,sim⟩|⟨_,s,sim⟩
    · obtain ⟨_,hi,c⟩ := ih _ (by omega) sim b
      exact ⟨_,by omega,SingleFollow.push s c⟩
    obtain ⟨_,le,c⟩ := SingleTwinSim.advance b s
    obtain ⟨_,hi,w⟩ := ih _ (by omega) sim c
    exact ⟨_,by omega,w⟩

theorem shorterStack (g : Shorten p q) (e : List Raw) : Shorten (stack p e) (stack q e) := by
  induction e generalizing p q with
  | nil => exact g
  | cons _ _ ih => exact ih (.pair g (hold _))

theorem shorterAfter (g : Shorten p q) : After rule p q := by
  intro e n v
  obtain ⟨_,old,a⟩ := hideExternal v
  obtain ⟨_,hi,b⟩ := shorterOn (shorterStack g _) a
  have h := inside b old
  rw [List.append_nil] at h
  exact ⟨_,_,hi,h⟩

theorem shorterTriple (g : Acts z .k) :
    After rule (R (.u ⋄ x ⋄ z)) (R x) :=
  shorterAfter (.pair (.drop g) (.pair (.drop g) (.drop g)))

end FrontierResearch.SingleLinked1215
