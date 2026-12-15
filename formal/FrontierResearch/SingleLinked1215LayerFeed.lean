import FrontierResearch.SingleLinked1215SoftPress

/-! The first neutral pass through a nonempty layer has a second
incoming walk. The proof uses only the outermost action. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- A step at the pair head may already be hidden below a final
lift. In that case the extra walk comes directly from the lift. -/
theorem forcedFeed (no : ¬Earn N) (free : ¬Encounter N) (lt : i<N)
    (path : Path rule p (.u ⋄ v ⋄ b)) (live : Live rule b)
    (u : Peak x p (w::e) s i) (act : On rule x s m)
    (h : Kite w) (src : Feed (p ⋄ w) e n) : Feed2 x s (n+i) := by
  induction i using Nat.strongRecOn generalizing p with
  | ind i ih =>
    cases u with
    | step d f =>
      cases path with
      | done => exact (stuckU d).elim
      | more st rest =>
        cases SingleSuffix.unique st d
        exact feedGrow2 (ih _ (by omega) (by omega) rest f
          (feedSoft src (.step (.left st) (softRefl _)))) (by omega)
    | k =>
      cases path with
      | more d => exact (stuckK d).elim
    | u =>
      cases path with
      | more d => exact (nu d).elim
    | pair f eq g =>
      cases path with
      | more d => exact (stuckU d).elim
      | done =>
        have a := Active.left (summit g act)
        have two := softLocked no free (by omega) (.inr live) f a eq.symm
          (kiteR h) (feedSoft src (.step fire (softRefl _)))
        exact feedGrow2 (deliver2 (softPress no free (by omega) g act h) two) (by omega)
    | lift f y =>
      obtain ⟨_,_,u,eq⟩ := y
      have peak := softPress no free (by omega) f (along u act) h
      exact feedGrow2 (feedLift (deliver peak src) ⟨_,_,u,eq⟩) (by omega)

theorem layeredFeed (no : ¬Earn N) (free : ¬Encounter N) (lt : i<N)
    (shape : Layers z) (u : Pass rule z v (w::e) s i) (len : e.length=s.length)
    (act : On rule v s m) (h : Kite w) (src : Feed (z ⋄ v ⋄ w) e n) :
    Feed2 v s (n+i) := by
  have top := (peaks no free).1 (by omega) u act (by rw [List.length_cons,len])
  have live := feedLive (deliver (softPress no free (by omega) top act h) src) act
  cases shape with
  | base _ path | add _ path =>
    exact forcedFeed no free lt (path v) live top act h src

theorem feedDoubles (no : ¬Earn N) (free : ¬Encounter N) (lt : n<N)
    (f : Feed2 p s n) (act : On rule p s m) :
    ∃ e l s' r i j k b, i+(j+k)≤n ∧ DoubleZero p e l s' r i j k b ∧ Revised s r := by
  obtain ⟨_,_,_,_,_,le,v,w,g⟩ := f
  obtain ⟨_,_,a⟩ := reviseAct act g
  obtain ⟨_,_,_,_,eq,h,len,u,l⟩ := twoWalks no free (by omega) v w a
  exact ⟨_,_,_,_,_,_,_,_,by omega,⟨v,h,u,len,l,a⟩,g⟩

theorem noFeedGuard (no : ¬Earn N) (free : ¬Encounter N) (lt : n<N)
    (f : Feed2 p s n) (act : On rule p s m) : ¬SingleRightFilter.Guard p := by
  obtain ⟨_,_,_,_,_,le,v,w,g⟩ := f
  obtain ⟨_,_,a⟩ := reviseAct act g
  exact (twoWalks no free (by omega) v w a).1


/-- The original neutral input and final self pass are still present.
Only the two walks on the left may end on a prepared version of o. -/
structure SecondCase (x z : Raw) (N : Nat) : Prop where
  first : Live rule x
  form : KForm (R (x ⋄ (.u ⋄ x ⋄ z)))
  ret : Path rule (Q (.u ⋄ x ⋄ z)) (x ⋄ (.u ⋄ x ⋄ z))
  ready : Ready x (.u ⋄ x ⋄ z) N
  data : ∃ o s r n i k m, n+i+k<N ∧
    Feed2 (x ⋄ Q (.u ⋄ x ⋄ z)) o n ∧
    Pass rule x (Q (.u ⋄ x ⋄ z)) o s i ∧ o.length=s.length ∧
    Pass rule (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z) s r k ∧ s.length=r.length ∧
    On rule (.u ⋄ x ⋄ z) r m ∧ ahead (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z)

theorem secondCase (no : ¬Earn N) (free : ¬Encounter N)
    (h : LayerCase x z N) : SecondCase x z (N-1) := by
  obtain ⟨_,_,_,_,i,_,_,_,lt,d,_,b,_,eq,f,len,g,len'⟩ := h.data
  obtain ⟨clock,alive⟩ := pivotClock no (by omega) d
  have u := Active.right d.second d.act
  have start : Feed (R (.u ⋄ x ⋄ z)) _ i := ⟨_,_,_,Nat.le_refl _,d.outer,.refl⟩
  have src := feedSoft start (.step fire (softRefl _))
  have incoming := layeredFeed no free (by omega) h.pat.shape f len (.right g u)
    (.zero (strictTop h.pat)) src
  have ready : Ready (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z) (N-1) :=
    ⟨clock,alive,fun st => mayEscape ⟨_,_,u⟩ st,_,_,_,_,by omega,d.second,
      Nat.le_of_eq d.right.symm,d.act⟩
  exact ⟨h.pat.first,h.pat.strictK,h.pat.returned,
    readyInner (fun y => no (grow y (by omega))) ready,_,_,_,_,_,_,_,by omega,
    incoming,g,len',d.second,d.right,d.act,clock⟩

def SecondTest :=
  ∀ {x z N}, ¬Earn N → ¬Encounter N → Shield N → ¬SecondCase x z N

theorem layersBySecond (test : SecondTest) : LayerTest := by
  intro x t y v N s r k no free quiet _ _ _ _ h
  exact test (fun a => no (grow a (by omega))) (restrictFree free (by omega))
    quiet (secondCase no free h)

end FrontierResearch.SingleLinked1215
