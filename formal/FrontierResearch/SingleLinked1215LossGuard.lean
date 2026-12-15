import FrontierResearch.SingleLinked1215ApplyGuard

/-! Testing a loss-one walk on a pair whose first slot has a unary head. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)
open SingleArity renaming trans → chase
open SingleTimeBase renaming trans → combine

theorem clearPath (c : Clear t p) (d : Path rule p q) : Clear t q := by
  induction d with
  | done => exact c
  | more d _ ih => exact ih (clearNext c d)

/-- A terminal loss before a peak would need a strict delay.
No restriction on the receiver or first slot is used here. -/
theorem terminalDelay (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (u : TakesEnd v e s p i) (len : s.length=e.length+1)
    (h : Tier v s j) : Later rule (p ⋄ v) (R v) := by
  induction u with
  | step d _ ih => exact before (.left d) (weaken (ih (by omega)))
  | @endBlock _ _ mid _ _ f w =>
    obtain ⟨_,act⟩ := tierOn h
    have lim := walkUpper no (by omega) w act
    intro _ _ test
    by_cases eq : mid.length=s.length
    · exact (noEarlyWalk free (by omega) ⟨_,_,w,eq⟩ h).elim
    exact before fire ((upper no (by omega) f (along w act)).2 (by omega)).1 test

/-- In the neutral-entry, loss-exit order the receiver is tested
on the blocked argument R(p). A last lift would give two walks
through U v p. The other action guards the whole triple. -/
theorem guardFromSelf (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (lt : i+j+k<N) (head : Path rule p (.u ⋄ y ⋄ w))
    (d : Path rule y (.k ⋄ v) ∨ Path rule y (.u ⋄ v))
    (live : Live rule v) (guard : Guard v)
    (u : EvenWalk (Q p) e l i)
    (g : Pass rule p p l s j) (len : s.length=l.length+1)
    (c : ahead p p) (z : Live rule (R p)) (a : Tier p s k) : Guard (R p) := by
  obtain ⟨_,act⟩ := tierOn a
  have q := Active.right g act
  have safe : Clear p (.u ⋄ y ⋄ w) := clearPath (t:=p) (p:=p) (fun d => mayEscape ⟨_,_,q⟩ d) head
  obtain ⟨_,_,cost,prev,g'⟩ := dropCount head g
  cases casesPass g' with
  | step st => exact (stuckU st).elim
  | endBlock f h =>
    have delay : Later rule (.u ⋄ y ⋄ w ⋄ p) (R p) := terminalDelay no free (by omega) (.endBlock (a:=y) (b:=w) f h) len a
    apply False.elim
    apply noLate c z
    intro _ _ r
    obtain ⟨_,_,hi,b⟩ := foldClock prev r
    obtain ⟨_,_,hi',a⟩ := delay b
    exact ⟨_,_,by omega,a⟩
  | inner f h =>
    have lim := (upper no (by omega) f (.right h act)).1
    rw [List.length_cons] at lim
    have lo := unaryLoses d h
    rcases d with d|d
    · exact (excludes ⟨_,d⟩ h).elim
    have clear : ¬ Wall p (w ⋄ (y ⋄ p) ⋄ R p) := fun bad => safe fire (.base bad)
    have way := Fold.join prev (Fold.step fire .here)
    have link := moveSource (fromWalk u) way
    have pay' := pay no free (by omega) f (.right h act) (by omega)
      (Wall.core (.feed .root)) clear link
    rcases pay' with hK|last
    · apply stepGuard (chase (SingleSuffix.left head (Q p)) (.more fire
        (chase (SingleSuffix.left (hK.acts _) _) (.more .k (SingleSuffix.left d _)))))
      exact .left guard
    have top := (peaks no free).1 (by omega) f (.right h act) (by rw [List.length_cons];omega)
    have cut := (press no free (by omega) top (.right h act)
      (Wall.core (.feed .root))).resolve_left clear
    obtain ⟨_,_,_,_,_,_,_,_,price,dbl⟩ := fromLast no free (by omega) u
      (.join way cut) (carry way last) (.right h act) (pack (SingleSuffix.left d _))
    exact (noTurning no free quiet live (turn no free (by omega) dbl live (guardOnTier a))).elim


theorem guardFromSquare (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (head : Path rule p (.u ⋄ y ⋄ w))
    (d : Path rule y (.k ⋄ v) ∨ Path rule y (.u ⋄ v)) (guard : Guard v)
    (f : Pass rule p (Q p) e s i) (len : s.length=e.length+1)
    (slow : ¬Later rule (R p) (R (Q p))) (a : Tier (Q p) s j) :
    Guard (R p) := by
  obtain ⟨_,act⟩ := tierOn a
  obtain ⟨_,_,cost,prev,f'⟩ := dropCount head f
  cases casesPass f' with
  | step st => exact (stuckU st).elim
  | endBlock g h =>
    have delay : Later rule (.u ⋄ y ⋄ w ⋄ Q p) (R (Q p)) :=
      terminalDelay no free (by omega) (.endBlock (a:=y) (b:=w) g h) len a
    apply False.elim
    apply slow
    intro _ _ r
    obtain ⟨_,_,hi,b⟩ := foldClock prev r
    obtain ⟨_,_,hi',a⟩ := delay b
    exact ⟨_,_,by omega,a⟩
  | inner g h =>
    have lim := (upper no (by omega) g (.right h act)).1
    rw [List.length_cons] at lim
    have lo := unaryLoses d h
    rcases d with d|d
    · exact (excludes ⟨_,d⟩ h).elim
    exact stepGuard (SingleSuffix.left head _) (.step fire
      (maxGuard no free (by omega) g (by omega) (.right h act)
        (stepGuard (SingleSuffix.left d _) (.left guard))))

theorem guardWalk (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (lt : i+j+k<N) (head : Path rule p (.u ⋄ y ⋄ w))
    (d : Path rule y (.k ⋄ v) ∨ Path rule y (.u ⋄ v))
    (u : Walk rule a b p tri thd e s i) (len : s.length=e.length+1)
    (h : Peak v p s r j) (end' : Tier v r k) : Guard (R p) := by
  obtain ⟨_,_,_,_,price,peak',act⟩ := end'
  have active := summit peak' act
  have guard := peakGuard peak'
  have on := summit h active
  have tier : Tier p s j := ⟨_,_,_,_,Nat.le_refl _,h,active⟩
  cases u with
  | left u =>
    cases u
    exact applyGuard no free (by omega) h active guard
  | @right _ _ _ _ _ _ _ mid _ _ _ f u =>
    cases u with
    | left u =>
      cases u
      rw [List.length_cons] at len
      have term := unaryTerminal no (by omega) head d f (by omega) (.left on)
      rcases terminalChoice no free (by omega) term (by omega) (.left on) with t|⟨_,_,le,g⟩
      · exact guardOnTier t
      exact (free ⟨_,_,_,_,_,_,_,_,by omega,g,(peaks no free).2 (by omega) h peak' act,act⟩).elim
    | right g u =>
      cases u
      have q := Active.right g on
      have hi := (upper no (by omega) f q).1
      have ne : mid.length ≠ s.length+1 := noSame no free (by omega) g on
      have low := (upper no (by omega) g on).1
      by_cases first : e.length=mid.length+1
      · exact peakGuard ((peaks no free).1 (by omega) f q first)
      by_cases same : e.length=mid.length
      · have term := unaryTerminal no (by omega) head d f same q
        rcases terminalChoice no free (by omega) term same q with t|⟨_,_,le,w'⟩
        · exact guardOnTier t
        exact guardFromSelf no free quiet (by omega) head d ⟨_,_,active⟩ guard w' g
          (by omega) ((upper no (by omega) f q).2 (by omega)).1 ⟨_,_,.right f q⟩ tier
      have term := unaryTerminal no (by omega) head d g (by omega) on
      rcases terminalChoice no free (by omega) term (by omega) on with t|⟨_,_,le,w'⟩
      · have slow : ¬Later rule (R p) (R (Q p)) := by
          intro late
          have clock : ahead p p := combine (weaken late) (both refl (both refl refl))
          obtain ⟨_,sp,z⟩ := ((upper no (by omega) g on).2
            (by omega)).2 clock ⟨_,_,.right f q⟩
          exact SingleRightFilter.avoid sp (by omega) (peakGuard h)
        exact guardFromSquare no free (by omega) head d guard f (by omega) slow t
      exact (noEarlyWalk free (by omega) w' tier).elim

end FrontierResearch.SingleLinked1215
