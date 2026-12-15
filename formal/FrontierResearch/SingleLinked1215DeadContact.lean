import FrontierResearch.SingleLinked1215ExactTriple

/-! A contact at the end of a dead triple. The constant case
fails because the contact square is live. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)

theorem shieldDown (h : Shield N) (le : n≤N) : Shield n := by
  intro _ _ _ _ _ lt f eq a c z _ _ _ _ _ _ _ cheap w p
  exact h (by omega) f eq a c z (by omega) w p

theorem deadOuter (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule x) (shape : ExactTriple p x)
    (head : Path rule q (.u ⋄ y ⋄ t)) (guard : Guard t)
    (path : Path rule y (.u ⋄ p)) (h : OuterLoss p q s r k N) : False := by
  obtain ⟨e,_,_,rfl,lt,src,a,_⟩ := onlyLeft no free (shieldDown quiet (by omega))
    head guard path h
  have tier : Tier q (Q q::e) k := ⟨_,_,_,_,Nat.le_refl _,h.peak,a⟩
  obtain ⟨_,_,le,f,u⟩ := tierPath (t:=Q q) (s:=e) head tier
  obtain ⟨_,_,_,cost,v,len,b⟩ := tierPair u
  obtain ⟨_,act⟩ := tierOn b
  obtain ⟨_,_,_,z,y⟩ := beforeZeros no free (by omega)
    (moveSource src f) guard v len.symm (.left act) path
  exact noOuterTriple no free quiet live shape ⟨_,_,a⟩ (bothSmaller z (by omega)) y

theorem deadCorner (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule x) (shape : ExactTriple p x) (ready : Ready x x N)
    (dead : ¬Live rule (R p)) (lt : i+j<N)
    (sh : Shift t e (t::l) l i k 0) (c : Corner t y v p l j r) (g : Guard t)
    (lv : Live rule (Q t)) : False := by
  rcases c.base with d|d
  · obtain ⟨_,_,act⟩ := lv
    obtain ⟨_,_,_,a⟩ := constantDelay no free (by omega) sh c g d act
    exact dead ⟨_,_,a⟩
  have fast : After rule (R p) (Q t) := fun u => (dead ⟨_,_,u⟩).elim
  obtain ⟨_,_,u⟩ := fromVariable no free lt sh c d fast
  have head := SingleSuffix.left c.first t
  have slot : Slotted (v ⋄ t) := ⟨_,_,_,head,.inr d⟩
  exact deadOuter no free quiet live shape head g d
    (u (noDeepTriple no free quiet live shape ready slot))

theorem deadContact (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule x) (shape : ExactTriple p x) (ready : Ready x x N)
    (dead : ¬Live rule (R p)) (lt : i+j<N)
    (w : EvenWalk t e s i) (u : Pending p r l t s j) : False := by
  induction i using Nat.strongRecOn generalizing e with
  | ind i ih =>
    have early : Before t s i := fun le h => ih _ le (by omega) h
    have extra := noExtended no free
    obtain rfl := emptyTail extra lt w u
    have pulse := pulsePending no free extra (by omega) u (e:=s) rfl
    obtain ⟨_,a⟩ := pendingOn u
    have g := stemGuard (pulseStem pulse)
    obtain ⟨_,_,_,move⟩ := shift no (by omega) g w a
    rcases separatePulse pulse with h|h
    · exact noEarlyWalk free lt w h
    have meet : Meeting p r _ _ _ _ i j _ _ :=
      ⟨fun q => no (grow q (by omega)),restrictFree free (by omega),
        restrictExtra extra (by omega),early,w,u,h,move⟩
    obtain ⟨rfl,rfl⟩ := onlyPush meet
    obtain ⟨_,_,c⟩ := lastContact meet
    exact deadCorner no free quiet live shape ready dead lt move c g
      ⟨_,_,exitActive move.exit a⟩

end FrontierResearch.SingleLinked1215
