import FrontierResearch.SingleLinked1215Lane

/-! Cost-preserving upper bounds after preparation. The last lift
of a fold supplies the next neutral walk if any lift was used. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleArity renaming trans → chase
open SingleTimeBase renaming trans → passAlong

variable {e' : List Raw} {p' : Raw}

theorem shortAct (v : Shrink rule p p') (u : On rule p e n)
    (es : Short rule e e') : ∃ j, j≤n ∧ On rule p' e' j := by
  induction v generalizing e e' n with
  | k | u => cases u
  | name =>
    cases u with
    | hit g => exact ⟨_,Nat.le_refl _,.hit ((length es).symm.trans g)⟩
  | step d _ ih =>
    obtain ⟨_,rfl,a⟩ := take d u
    obtain ⟨_,b,h⟩ := ih a es
    exact ⟨_,by omega,h⟩
  | pair f g left right =>
    rcases parts u with h|⟨_,_,_,rfl,v,h⟩
    · obtain ⟨_,b,y⟩ := left h (.cons g es)
      exact ⟨_,b,.left y⟩
    obtain ⟨_,_,v',s,l⟩ := shortPass v f g es
    obtain ⟨_,b,y⟩ := right h s
    exact ⟨_,by omega,.right v' y⟩

theorem preparedAfter (v : Shrink rule p p') : After rule p p' := by
  intro e n h
  obtain ⟨_,b,g⟩ := shortAct v h (sameList _ _)
  exact ⟨_,_,b,g⟩

theorem prepareR (v : Shrink rule p p') : Shrink rule (R p) (R p') :=
  .pair v (.pair v v)

theorem shortEven (v : Shrink rule p p') (u : EvenWalk p e r i)
    (es : Short rule e e') :
    ∃ s j, EvenWalk p' e' s j ∧ Short rule r s ∧ j≤i := by
  obtain ⟨a,b,h,g⟩ := u
  have small : Smaller rule (i+1) := fun _ f x y s => shortPass f x y s
  obtain ⟨_,_,w,s,l⟩ :=
    walk small (Nat.lt_succ_self i) h (same _ a) (same _ b) v es
  exact ⟨_,_,⟨_,_,w,(length es).symm.trans (g.trans (length s))⟩,s,l⟩

theorem foldClock (u : Fold v p e s n) : After rule p v := by
  induction u with
  | here => exact refl
  | step d _ ih => exact weaken (before d ih)
  | lift _ _ ih => exact passAlong ih (both refl (both refl refl))
  | join _ _ l r => exact passAlong l r

/-- Last lift, if any, with its actual input and output lists. -/
theorem splitFold (u : Fold v p e s n) :
    (Path rule p v ∧ e=s) ∨
      ∃ y l i j, i+j≤n ∧ Fold (R y) p e l i ∧ EvenWalk y l s j ∧ Path rule y v := by
  induction u with
  | here => exact .inl ⟨.done,rfl⟩
  | step d _ ih =>
    rcases ih with ⟨f,g⟩|⟨_,_,_,_,le,b,h,r⟩
    · exact .inl ⟨.more d f,g⟩
    exact .inr ⟨_,_,_,_,by omega,.step d b,h,r⟩
  | lift f g _ => exact .inr ⟨_,_,_,_,Nat.le_refl _,f,g,.done⟩
  | join f _ left right =>
    rcases right with ⟨w,rfl⟩|⟨_,_,_,_,le,b,h,r⟩
    · rcases left with ⟨l,g⟩|⟨_,_,_,_,le,b,h,r⟩
      · exact .inl ⟨chase l w,g⟩
      exact .inr ⟨_,_,_,_,by omega,b,h,chase r w⟩
    exact .inr ⟨_,_,_,_,by omega,.join f b,h,r⟩

theorem endFold (u : Fold v p e s n) :
    (Path rule p v ∧ e=s) ∨
      ∃ y l i, i≤n ∧ After rule p (R y) ∧ EvenWalk y l s i ∧ Path rule y v := by
  rcases splitFold u with g|⟨_,_,_,_,le,b,h,r⟩
  · exact .inl g
  exact .inr ⟨_,_,_,by omega,foldClock b,h,r⟩

theorem downstream (u : Fold v p e s n) (h : EvenWalk p l e j) :
    ∃ l' s' i, i≤j+n ∧ EvenWalk v l' s' i ∧ Short rule s s' := by
  rcases endFold u with ⟨w,rfl⟩|⟨_,_,_,le,_,g,w⟩
  · obtain ⟨_,_,a,b,k⟩ := shortEven (pack w) h (sameList _ _)
    exact ⟨_,_,_,by omega,a,b⟩
  obtain ⟨_,_,a,b,k⟩ := shortEven (pack w) g (sameList _ _)
  exact ⟨_,_,_,by omega,a,b⟩


theorem noFoldReturn (h : Flat t e s r i j m k) (v : Fold x (Q t) l e' n)
    (ret : Path rule x t) : False := by
  rcases endFold v with ⟨p,_⟩|⟨_,_,_,_,d,_,p⟩
  · exact Nat.lt_irrefl _ (larger (square h.outer h.inner h.gain h.innerLo (chase p ret)))
  have back : After rule (Q t) (R t) :=
    passAlong d (preparedAfter (prepareR (pack (chase p ret))))
  obtain ⟨delay,_,_,_,_,_,w,_⟩ := h.direct
  exact strictReverse delay ⟨_,_,along w (.right h.inner h.act)⟩
    (both back (both back back))

theorem backK (h : Flat t e s r i j m k) (v : Fold (R x) (Q t) l e' n)
    (d : Path rule x (.k ⋄ t)) : False :=
  noFoldReturn h v (chase (SingleSuffix.left d _) (.more .k .done))

theorem extraLift (h : Flat t e s r i j m k)
    (v : Fold (R x) (Q t) l e' n) (d : Path rule x (.u ⋄ t)) :
    ∃ y l' a, a≤n ∧ After rule (Q t) (R y) ∧ EvenWalk y l' e' a ∧
        Path rule y (R x) := by
  rcases endFold v with ⟨p,_⟩|g
  · exact (noLane h (pathLane p (liftLane h.least .root d))).elim
  exact g

theorem walkLive (h : EvenWalk t e s i) (a : On rule t s m) : Live rule (R t) := by
  obtain ⟨_,_,f,_⟩ := h
  exact ⟨_,_,along f a⟩

/-- Two consecutive neutral walks leave no gain on either part of
the inner one. In particular the inner source must be unguarded. -/
theorem twoWalks (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (u : EvenWalk (R t) e s i) (v : EvenWalk t s r j) (act : On rule t r m) :
    ¬SingleRightFilter.Guard t ∧
    ∃ l b c, j=b+c ∧ Pass rule t (Q t) s l b ∧ s.length=l.length ∧
      Pass rule t t l r c ∧ l.length=r.length := by
  rcases gateCases no (by omega) v act with
    ⟨_,_,_,rfl,f,len,p⟩|⟨_,_,_,rfl,f,h,g,k⟩|⟨_,_,_,rfl,_,_,g,k⟩
  · have a := exitActive p act
    exact (free ⟨_,_,_,_,_,_,_,_,by omega,u,(peaks no free).1 (by omega) f a len,a⟩).elim
  · have clk : ahead t t := evenAhead no free (by omega) v act
    obtain ⟨_,sp,eq⟩ := ((upper no (by omega) g act).2 (by omega)).2 clk (walkLive v act)
    exact ⟨SingleRightFilter.avoid sp (by omega),_,_,_,rfl,f,h,g,k⟩
  exact (noSame no free (by omega) g act k).elim

end FrontierResearch.SingleLinked1215
