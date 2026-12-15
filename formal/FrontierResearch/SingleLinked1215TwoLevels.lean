import FrontierResearch.SingleLinked1215Recur

/-! A maximal pass by the square of a unary U exposes a pair of consecutive neutral walks. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- For a maximal passage an exposed live first slot suffices,
even without liveness of the whole operator. -/
theorem firstLive (no : ¬Earn N) (free : ¬Encounter N) (lt : i<N)
    (u : Pass rule (.u ⋄ a ⋄ b) x e s i) (hi : e.length=s.length+1)
    (act : On rule x s m) (live : Live rule a) (early : Before x s i) : False := by
  cases casesPass u with
  | step d => exact stuckU d
  | inner f g =>
    have a := (upper no (by omega) f (.right g act)).1
    have b := (upper no (by omega) g act).1
    rw [List.length_cons] at a
    apply level no free g (by omega) live (by omega) act
    rintro ⟨_,_,_,le,w⟩
    exact early (by omega) w
  | endBlock f g =>
    have a := (upper no (by omega) f (along g act)).1
    have b := walkUpper no (by omega) g act
    exact early (by omega) ⟨_,_,g,by omega⟩

/-- A maximal passage by Q(U a) with live a must have TWO neutral
walks in sequence, ending on the original list. -/
theorem twoLevels (no : ¬Earn N) (free : ¬Encounter N) (lt : i<N)
    (u : Pass rule (Q (.u ⋄ a)) y e s i) (hi : e.length=s.length+1)
    (act : On rule y s m) (live : Live rule a)
    (miss : ∀ {l r j k}, j+k<i → EvenWalk (R y) r l j → EvenWalk y l s k → False) :
    False := by
  cases casesPass u with
  | step d => exact stuckU d
  | inner f g =>
    have a := (upper no (by omega) g act).1
    cases casesPass f with
    | step d => exact nu d
    | one => simp only [List.length_cons] at a hi;omega
  | endBlock f g =>
    have a := (upper no (by omega) f (along g act)).1
    have b := walkUpper no (by omega) g act
    apply firstLive no free (by omega) f (by omega) (along g act) live
    intro _ _ le w
    exact miss (by omega) w ⟨_,_,g,by omega⟩


theorem pivotClock (no : ¬Earn N) (le : j≤N)
    (h : DoubleZero x e l s r i j k m) : ahead x x ∧ Live rule (R x) := by
  have act := Active.right h.second h.act
  exact ⟨((upper no le h.first act).2 (Nat.le_of_eq h.left.symm)).1,_,_,.right h.first act⟩

/-- Only the cost k of the neutral self pass has to decrease.
Its incoming comparison and the liveness of the triple are kept. -/
theorem noSelfA (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule a) (le : k<N)
    (self : Pass rule (R (.u ⋄ a)) (R (.u ⋄ a)) s r k)
    (right : s.length=r.length) (actX : On rule (R (.u ⋄ a)) r m)
    (clk : ahead (R (.u ⋄ a)) (R (.u ⋄ a))) (lv : Live rule (R (R (.u ⋄ a)))) :
    False := by
  induction k using Nat.strongRecOn generalizing a s r m with
  | ind k ih =>
    have p := pivotSelf no free (by omega) self right actX clk lv live (.inl (guardReceiver _))
    obtain ⟨_,_,_,_,_,cost,_,_,f,top,g,len,_⟩ := p.parts
    apply twoLevels no free (by omega) f (by rw [List.length_cons,top]) (.right g actX) live
    intro _ _ _ _ cheap outer inner
    obtain ⟨_,_,_,_,price,path,u,act⟩ :=
      pivotLanding no free quiet p clk lv le (by omega) g len inner
    have step := prepareR (pack path)
    rcases liftDouble no free (by omega) inner u act step with
      head|⟨_,_,_,_,_,_,_,_,bound,_,dbl⟩
    · obtain ⟨_,_,_,_,_,_,_,_,bound,_,dbl⟩ :=
        prepareDouble no free (by omega) outer inner (.right g actX) (preparePath head step)
      obtain ⟨c,v⟩ := pivotClock no (by omega) dbl
      exact ih _ (by omega) ⟨_,_,actX⟩ (by omega) dbl.second dbl.right dbl.act c v
    obtain ⟨c,v⟩ := pivotClock no (by omega) dbl
    exact ih _ (by omega) ⟨_,_,actX⟩ (by omega) dbl.second dbl.right dbl.act c v

theorem noUnarySquare (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule a) (le : i+(j+k)<N)
    (h : DoubleZero (R (.u ⋄ a)) e l s r i j k m) : False := by
  obtain ⟨clk,lv⟩ := pivotClock no (by omega) h
  exact noSelfA no free quiet live (by omega) h.second h.right h.act clk lv

theorem notFlat (h : Flat t e s r i j m k) (quiet : Shield (i+j)) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,lt,d,_⟩ := turnFlat h quiet
  exact noUnarySquare h.least h.earlier quiet ⟨_,_,h.act⟩ lt d

end FrontierResearch.SingleLinked1215
