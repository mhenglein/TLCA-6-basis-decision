import FrontierResearch.SingleLinked1215Quiet

/-! The two right occurrences would end at guarded receivers. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)
open SingleTimeBase renaming trans → combine

/-- Keep both costs when passing after head steps on the operator. -/
theorem dropCount (d : Path rule p q) (u : Pass rule p v e s i) :
    ∃ j k, j+k=i ∧ Fold (q ⋄ v) (p ⋄ v) e e j ∧ Pass rule q v e s k := by
  induction d generalizing i with
  | done => exact ⟨_,_,Nat.zero_add _,.here,u⟩
  | more d _ ih =>
    obtain ⟨_,rfl,g⟩ := needed d u
    obtain ⟨_,_,eq,h,k⟩ := ih g
    exact ⟨_,_,by omega,.step (.left d) h,k⟩

theorem guardOnTier (h : Tier p e i) : Guard p := by
  obtain ⟨_,_,_,_,_,u,_⟩ := h
  exact peakGuard u

theorem neverLoss (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    (lt : i+j+k<N) (head : Path rule p (.u ⋄ y ⋄ t))
    (guard : Guard t) (d : Path rule y (.u ⋄ x)) (live : Live rule x)
    (src : Source (p ⋄ z) e i) (clk : ¬Later rule (p ⋄ z) (R z))
    (u : Pass rule p z e s j) (len : s.length=e.length+1) (h : Tier z s k) : False := by
  have g := guardOnTier h
  obtain ⟨_,act⟩ := tierOn h
  obtain ⟨_,_,cost,f,v⟩ := dropCount head u
  cases casesPass v with
  | step w => exact stuckU w
  | inner a b =>
    obtain ⟨_,_,v⟩ := SingleTwinLoop.drop d b
    cases casesPass v with
    | step w => exact nu w
    | one =>
      simp only [List.length_cons] at len
      exact priorGuard no free quiet (by omega) (moveSource src f) guard
        a (by rw [List.length_cons];omega) (.right b act) d live (.inl g)
  | @endBlock _ _ _ _ mid _ _ _ a b =>
    by_cases r : mid.length≤e.length
    · have later : Later rule (.u ⋄ y ⋄ t ⋄ z) (R z) := before fire ((upper no (by omega) a (along b act)).2 r).1
      apply clk
      intro _ _ run
      obtain ⟨_,_,le,r⟩ := foldClock f run
      obtain ⟨_,_,hi,t⟩ := later r
      exact ⟨_,_,by omega,t⟩
    have lim := walkUpper no (by omega) b act
    exact noEarlyWalk free (by omega) ⟨_,_,b,by omega⟩ h

theorem neverPush (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    (lt : i+k<N) (head : Path rule p (.u ⋄ y ⋄ t))
    (guard : Guard t) (d : Path rule y (.u ⋄ x)) (live : Live rule x)
    (src : Source (p ⋄ z) e i) (h : Tier p (z::e) k) : ¬Pays z := by
  obtain ⟨_,_,le,f,tier⟩ := tierPath (t:=z) (s:=e) head h
  obtain ⟨_,_,_,cost,u,len,a⟩ := tierPair tier
  obtain ⟨_,act⟩ := tierOn a
  exact priorGuard no free quiet (by omega) (moveSource src f) guard
    u len.symm (.left act) d live


/-- The neutral passage cannot take the inner occurrence because
y always loses one. The terminal either has a maximal prefix or
supplies the next neutral walk. -/
theorem neutralSlot (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i<N) (head : Path rule p (.u ⋄ y ⋄ t))
    (d : Path rule y (.u ⋄ x))
    (u : Pass rule p z e s i) (len : e.length=s.length) (a : On rule z s m) :
    Tier (p ⋄ z) e i ∨ ∃ l j, j<i ∧ EvenWalk z l s j := by
  generalize eq₀ : Raw.u ⋄ y ⋄ t=q at head
  induction head generalizing i with
  | more st _ ih =>
    obtain ⟨_,rfl,f⟩ := needed st u
    rcases ih (by omega) f eq₀ with h|⟨_,_,bound,w⟩
    · exact .inl (tierPre (.left st) h)
    exact .inr ⟨_,_,by omega,w⟩
  | done =>
    subst_vars
    cases casesPass u with
    | step st => exact (stuckU st).elim
    | inner f g =>
      have h := (upper no (by omega) f (.right g a)).1
      obtain ⟨_,_,v⟩ := SingleTwinLoop.drop d g
      cases casesPass v with
      | step st => exact (nu st).elim
      | one => apply False.elim; simp only [List.length_cons] at h len;omega
    | @endBlock _ _ _ _ mid _ _ _ f g =>
      have h := (upper no (by omega) f (along g a)).1
      have b := walkUpper no (by omega) g a
      by_cases eq : mid.length=s.length
      · exact .inr ⟨_,_,by omega,_,_,g,eq⟩
      have top := (peaks no free).1 (by omega) f (along g a) (by omega)
      exact .inl ⟨_,_,_,_,by omega,.step fire top,along g a⟩

theorem noFinalRight (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    {d : Nat} (lt : d+i+j+k<N) (head : Path rule p (.u ⋄ y ⋄ t))
    (guard : Guard t) (path : Path rule y (.u ⋄ x)) (live : Live rule x)
    (src : Source (R p) e d)
    (f : Pass rule p (Q p) e l i) (g : Pass rule p p l s j)
    (len : s.length=e.length+1) (h : Tier p s k) : False := by
  have pg := guardOnTier h
  obtain ⟨_,act⟩ := tierOn h
  have q := Active.right g act
  have a := (upper no (by omega) f q).1
  have b := (upper no (by omega) g act).1
  have ne : e.length≠l.length+1 := fun eq =>
    sourceExcludes free (j:=i) (by omega) src
      ⟨_,_,_,_,Nat.le_refl i,(peaks no free).1 (by omega) f q eq,q⟩
  have ng : l.length≠s.length+1 := noSame no free (by omega) g act
  by_cases eq : e.length=l.length
  · rcases neutralSlot no free (by omega) head path f eq q with top|⟨_,_,le,w⟩
    · exact sourceExcludes free (by omega) src top
    have clk : ahead p p := ((upper no (by omega) f q).2 (by omega)).1
    have lv : Live rule (R p) := ⟨_,_,.right f q⟩
    exact neverLoss no free quiet (by omega) head guard path live (fromWalk w)
      (noLate clk lv) g (by omega) h
  rcases neutralSlot no free (by omega) head path g (by omega) act with top|⟨_,_,le,w⟩
  · have clk : ¬Later rule (R p) (R (Q p)) := by
      intro late
      have clock : ahead p p := combine (weaken late) (both refl (both refl refl))
      obtain ⟨_,sp,z⟩ := ((upper no (by omega) g act).2
        (by omega)).2 clock ⟨_,_,.right f q⟩
      exact SingleRightFilter.avoid sp (by omega) pg
    exact neverLoss no free quiet (by omega) head guard path live src clk f (by omega) top
  exact noEarlyWalk free (by omega) w h


/-- The original walk from R(p) in the terminal alternative must
be the zero-cost push. The *square* is unguarded. -/
theorem onlyLeft (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    (head : Path rule p (.u ⋄ y ⋄ t)) (guard : Guard t)
    (path : Path rule y (.u ⋄ x)) (h : OuterLoss x p s r k N) :
    ∃ e i m, s=Q p::e ∧ i+k<N ∧ Source (R p) e i ∧ On rule x r m ∧ ¬Pays (Q p) := by
  obtain ⟨_,_,_,_,_,_,lt,src,w,len,a⟩ := h.data
  have tier : Tier p s k := ⟨_,_,_,_,Nat.le_refl _,h.peak,a⟩
  have live : Live rule x := ⟨_,_,a⟩
  cases w with
  | left w =>
    cases w
    exact ⟨_,_,_,rfl,by omega,src,a,neverPush no free quiet (by omega) head guard path live src tier⟩
  | right f w =>
    cases w with
    | left w =>
      cases w
      rw [List.length_cons] at len
      rcases neutralSlot no free (by omega) head path f (by omega) (.left (summit h.peak a)) with
        top|⟨_,_,hi,g⟩
      · exact (sourceExcludes free (by omega) src top).elim
      exact (neverPush no free quiet (by omega) head guard path live (fromWalk g)
        tier (.inl (guardOnTier tier))).elim
    | right u w =>
      cases w
      exact (noFinalRight no free quiet (by omega) head guard path live src f u len tier).elim

end FrontierResearch.SingleLinked1215
