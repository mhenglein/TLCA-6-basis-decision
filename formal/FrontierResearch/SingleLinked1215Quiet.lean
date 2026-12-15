import FrontierResearch.SingleLinked1215Variable

/-! A pair of neutral passes without a peak at entry. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)

/-- For the pivot argument the preceding walk into R(y) can
be replaced by the absence of one peak on the given list. -/
theorem noPaidBoth (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule x) (guard : Pays z)
    (h : BothZero (.u ⋄ x ⋄ z) r N) (act : On rule (.u ⋄ x ⋄ z) r m) : False := by
  obtain ⟨e,s,i,j,lt,f,left,g,right,stop⟩ := h
  have clock : ahead (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z) :=
    ((upper no (by omega) f (.right g act)).2 (Nat.le_of_eq left.symm)).1
  have active : Live rule (R (.u ⋄ x ⋄ z)) := ⟨_,_,.right f (.right g act)⟩
  have p := pivotSelf no free (by omega) g right act clock active live guard
  have un := forceUniform no free quiet p clock active (by omega) live
  obtain ⟨_,_,_,b,w,a⟩ := (reversal no free quiet p clock active (by omega)).high
  have aa := summit w a
  apply noCross no free live un
  cases casesPass f with
  | step d => exact (stuckU d).elim
  | @inner _ _ _ _ mid _ _ _ u v =>
    have hi := (upper no (by omega) u (.right v aa)).1
    rw [List.length_cons] at hi
    have lim := (upper no (by omega) v aa).1
    have ne : mid.length≠s.length+1 :=
      fun eq => plainDead (plainOnPeak no free (by omega) v eq w a) live
    obtain ⟨_,_,cost,z'⟩ := paysWalk no free (by omega) guard u (.right v aa)
      (by rw [List.length_cons];omega)
    exact ⟨_,_,_,_,_,_,by omega,z',v,by omega,_,_,_,_,Nat.le_refl _,w,a⟩
  | @endBlock _ _ _ _ mid _ _ _ u v =>
    have hi := (upper no (by omega) u (along v aa)).1
    have lim := walkUpper no (by omega) v aa
    by_cases eq : mid.length=s.length
    · exact (free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,v,eq⟩,w,a⟩).elim
    have top := (peaks no free).1 (by omega) u (along v aa) (by omega)
    exact (stop ⟨_,_,_,_,by omega,.step fire top,along v aa⟩).elim


theorem fromApplied (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j<N) (sourced : Source (p ⋄ v ⋄ w) e i) (guard : Guard p)
    (f : Pass rule p v (w::e) s j) (len : e.length=s.length)
    (a : On rule v s m) : BothZero v s j := by
  refine zerosUnder no free (by omega) (.inl guard) f (by rw [List.length_cons,len]) a ?_
  rintro ⟨_,_,eq,h⟩
  cases eq
  exact sourceExcludes free le sourced h

/-- Preparing y inside y z must also prepare every copy in the
preceding walk. Only a pointwise preparation of the final list is asserted. -/
theorem appliedAfter (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j<N) (src : Source (p ⋄ v ⋄ w) e i) (guard : Guard p)
    (f : Pass rule p v (w::e) s j) (len : e.length=s.length)
    (a : On rule v s m) (d : Shrink rule v y) :
    ∃ r k, k≤m ∧ BothZero y r j ∧ On rule y r k := by
  obtain ⟨_,_,_,_,_,cost,b,g⟩ := src
  obtain ⟨_,_,_,hi,u,h⟩ := downstream g b
  obtain ⟨_,_,f',s',le'⟩ := shortPass f (same _ p) d (.cons (same _ w) h)
  obtain ⟨_,_,walk,z,c⟩ := shortEven (.pair (.pair (same _ p) d) (same _ w)) u (sameList _ _)
  obtain ⟨_,_,f'',s'',lt⟩ := shortPass f' (same _ p) (same _ y) (.cons (same _ w) z)
  obtain ⟨_,l,a'⟩ := shortAct d a s'
  obtain ⟨_,k,a''⟩ := shortAct (same _ _) a' s''
  have eq := ((length h).trans (length z)).symm.trans (len.trans ((length s').trans (length s'')))
  exact ⟨_,_,by omega,bothSmaller (fromApplied no free (by omega)
    (fromWalk walk) guard f'' eq a'') (by omega),a''⟩

theorem tierPath (d : Path rule p q) (h : Tier p e i) : ∃ n k, n+k≤i ∧
    Fold (q ⋄ t) (p ⋄ t) s s n ∧ Tier q e k := by
  induction d generalizing i with
  | done => exact ⟨_,_,by omega,.here,h⟩
  | more d _ ih =>
    obtain ⟨_,lt,h⟩ := tierStep d h
    obtain ⟨_,_,hi,u,v⟩ := ih h
    exact ⟨_,_,by omega,.step (.left d) u,v⟩

theorem stepGuard (d : Path rule p q) (g : Guard q) : Guard p := by
  induction d with
  | done => exact g
  | more d _ ih => exact .step d (ih g)


/-- In a sourced application, the receiver t must pass y z
maximally. Both zeros follow on the prepared term U x z. -/
theorem beforeZeros (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j+1<N) (src : Source (.u ⋄ y ⋄ t ⋄ z) e i) (guard : Guard t)
    (f : Pass rule t (y ⋄ z) (R z::e) s j) (len : e.length=s.length)
    (a : On rule (y ⋄ z) s m) (d : Path rule y (.u ⋄ x)) :
    ∃ r k, k≤m ∧ BothZero (.u ⋄ x ⋄ z) r j ∧ On rule (.u ⋄ x ⋄ z) r k := by
  have path : Fold _ _ e e 1 := .step (fire (a:=y) (b:=t) (t:=z)) .here
  have prep := pack (SingleSuffix.left d z)
  -- Expose the contraction before applying the source test.
  exact appliedAfter no free (by omega) (moveSource src path) guard f len a prep

theorem priorGuard (no : ¬Earn N) (free : ¬Encounter N)
    (quiet : Shield (N-1)) (le : i+j+1<N)
    (src : Source (.u ⋄ y ⋄ t ⋄ z) e i) (guard : Guard t)
    (f : Pass rule t (y ⋄ z) (R z::e) s j) (len : e.length=s.length)
    (a : On rule (y ⋄ z) s m) (d : Path rule y (.u ⋄ x))
    (live : Live rule x) : ¬Pays z := by
  obtain ⟨_,_,_,h,b⟩ := beforeZeros no free (by omega) src guard f len a d
  intro g
  exact noPaidBoth (fun u => no (grow u (by omega))) (restrictFree free (by omega))
    quiet live g (bothSmaller h (by omega)) b

end FrontierResearch.SingleLinked1215
