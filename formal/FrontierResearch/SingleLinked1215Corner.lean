import FrontierResearch.SingleLinked1215Opaque

/-! The exceptional contact must end in U on a unary head, with its triple in the second slot. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}
variable {B : Raw} {D : List Raw}


open SingleRightFilter (Guard)

theorem meetingFresh (h : Meeting B D t e s l i j k n) : Clear t t := by
  obtain ⟨_,act⟩ := pendingOn h.pending
  have u := exitActive h.move.exit act
  intro _ v
  exact mayEscape ⟨_,_,u⟩ v

theorem journeyClear (no : ¬Earn N) (le : i≤N)
    (v : Journey t q r p e i) (clear : Clear t p)
    (act : On rule (q ⋄ t) r m) : Clear t q := by
  induction v with
  | done => exact clear
  | step d _ ih => exact ih (by omega) (clearNext clear d)
  | inner u eq v ih =>
    have un := noInnerWall no (by omega) clear u (onward v act) (by omega)
    intro _ d
    exact ih (by omega) (fun d w => un (.pre d w)) d

/-- The last two applications have a prescribed form. Keep the
maximal primitive passage by U as well as the actual certificate. -/
structure Corner (t y v x : Raw) (l : List Raw) (j : Nat) (D : List Raw) : Prop where
  first : Path rule v (.u ⋄ y)
  base : Path rule y (.k ⋄ x) ∨ Path rule y (.u ⋄ x)
  data : ∃ e s o d u c b f m, d+(u+1+(c+b))=j ∧
    Journey t (.u ⋄ v ⋄ R y) e t l d ∧
    Pass rule (R y) (v ⋄ t) (R t::e) s u ∧ (R t::e).length=s.length ∧
    Peak y v (t::s) o c ∧ Pass rule .u y (t::s) o f ∧ f≤c ∧
    Peak x y o D b ∧ On rule x D m

theorem lastContact (h : Meeting B D t e s l i j k n) :
    ∃ y v, Corner t y v B l j D := by
  obtain ⟨eq,rfl⟩ := onlyPush h
  subst s
  obtain ⟨_,_,_,_,cost,path,last⟩ := finalPosition h.pulse
  have fresh : Clear t t := meetingFresh h
  have pos := stepsCost h.move.pass
  have price := h.move.price
  obtain ⟨_,act⟩ := pendingOn h.pending
  have active := exitActive h.move.exit act
  cases last with
  | bare f _ g a =>
    obtain ⟨_,_,_,_,_,u,_⟩ := bandPeak g a
    have := stepsCost f
    exact (obstructLast h (by omega) path (.left (.right f (bandOn g a))) (peakGuard u)).elim
  | @one v y e' s' _ _ m f len g a =>
    have on := Active.left (Active.left (Active.right f (bandOn g a)))
    have clear : Clear t (.u ⋄ v ⋄ R y) := by
      intro _ k
      exact journeyClear h.ordinary (by omega) path fresh on k
    obtain ⟨_,_,rfl,rfl,recv,b⟩ := bareNeutral f len
    cases g with
    | add cert model lower =>
      obtain ⟨_,_,op,head,le,prim⟩ := model
      rcases op with rfl|rfl
      · obtain ⟨_,_,_,u,_⟩ := retainConstant h.ordinary h.earlier (by omega)
          path (.inner (underPath head)) fresh on h.move.pass h.move.gain active
        exact (noBareConstant h.ordinary h.earlier h.quiet (by omega) f len cert
          head prim lower a clear u).elim
      cases lower with
      | one w top =>
        exact ⟨_,_,head,top,_,_,_,_,_,_,_,_,_,cost,path,recv,b,cert,prim,le,w,a⟩

theorem cornerTest (h : Corner t y v x l j D) :
    ∃ z e s i k m, i+k<j ∧ Pass rule t (y ⋄ z) (R z::e) s i ∧
      e.length=s.length ∧ Peak x y (z::s) D k ∧ On rule x D m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cost,_,_,_,p,w,le,g,a⟩ := h.data
  have hi := peakGain p
  cases casesPass w with
  | step d => cases d
  | u f =>
    simp only [List.length_cons] at hi
    exact ⟨_,_,_,_,_,_,by omega,f,by omega,g,a⟩


/-- This is a list of three outstanding exclusions. In particular
the Contact case does not assume an ordinary maximal certificate. -/
structure ThreeTests : Prop where
  regular : ∀ {t x e s r l i j m k n}, Junction t x e s r l i j m k n →
    ¬Contact (i+j) → Tip t l k (i+j) →
    (∀ d, Under (.u ⋄ d) t → Live rule d → ¬Turning d t (.u ⋄ d ⋄ t) (i+j))
  flat : ∀ {t e s r i j m k}, Flat t e s r i j m k → ¬Contact (i+j) →
    ¬Turning t (Q (.u ⋄ t)) (R (.u ⋄ t)) (i+j)
  special : ∀ {B D t e l i j k}, Meeting B D t e (t::l) l i j k 0 →
    (∀ y v, ¬Corner t y v B l j D)

theorem noRegular (test : ThreeTests) (no : ¬Earn (i+j))
    (free : ¬Encounter (i+j)) (quiet : ¬Contact (i+j))
    (w : EvenWalk t e s i) (v : Tier t s j) : False := by
  obtain ⟨_,_,d,_,le,p,a⟩ := v
  have eq : j=d := by
    by_cases h : d<j
    · exact (free ⟨_,_,_,_,_,_,_,_,by omega,w,p,a⟩).elim
    omega
  subst d
  obtain ⟨l,k,n,u⟩ := shift no (by omega) (peakGuard p) w (summit p a)
  have := u.price
  have h := (peaks no free).1 (by omega) u.pass (exitActive u.exit (summit p a)) u.gain
  have point : Junction _ _ _ _ _ _ _ _ _ _ _ := ⟨no,free,w,p,a,u,h⟩
  obtain ⟨_,d,live,b⟩ := turnJunction point
  exact test.regular point quiet (secondJunction point) _ d live b

theorem noEarlier (test : ThreeTests) (no : ¬Earn N) : ¬Encounter N ∧ ¬Contact N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    constructor
    · rintro ⟨t,x,e,s,r,i,j,m,lt,w,p,a⟩
      have small : ¬Earn (i+j) := fun q => no (grow q (by omega))
      obtain ⟨free,quiet⟩ := ih _ lt small
      exact noRegular test small free quiet w ⟨_,_,_,_,Nat.le_refl _,p,a⟩
    rintro ⟨l,t,e,s,i,j,B,D,lt,w,b⟩
    have small : ¬Earn (i+j) := fun q => no (grow q (by omega))
    obtain ⟨free,quiet⟩ := ih _ (by omega) small
    have empty : l=[] := by
      cases l with
      | nil => rfl
      | cons =>
        obtain ⟨_,_,_,_,le,h,d⟩ := cutPending b (xs:=[]) rfl (by simp)
        obtain ⟨_,_,_,_,le',p,_⟩ := d
        have := peakCost p
        exact (quiet ⟨_,_,_,_,_,_,_,_,by omega,w,h⟩).elim
    subst l
    have pulse : Pulse B D t s j := pulsePending small free (noExtra quiet) (by omega) b (e:=s) rfl
    obtain ⟨_,a⟩ := pendingOn b
    obtain ⟨l,k,n,u⟩ := shift small (by omega) (stemGuard (pulseStem pulse)) w a
    rcases separatePulse pulse with h|h
    · exact noRegular test small free quiet w h
    have meet : Meeting B D t e s l i j k n := ⟨small,free,noExtra quiet,
      fun _ y => quiet ⟨_,_,_,_,_,_,_,_,by omega,y,b⟩,w,b,h,u⟩
    obtain ⟨rfl,rfl⟩ := onlyPush meet
    obtain ⟨_,_,c⟩ := lastContact meet
    exact test.special meet _ _ c

theorem threeExclude (test : ThreeTests) : ∀ N, ¬Earn N := by
  apply noEvent
  intro t e s r i j m k h _
  obtain ⟨free,quiet⟩ := noEarlier test h.least
  have live : Live rule t := ⟨_,_,h.act⟩
  have a : On rule (Q t) s (j+m) := .right h.inner h.act
  have l := h.innerLo
  have g := h.gain
  have b := h.outerHi
  have eq := h.defect
  by_cases same : s.length=r.length
  · have maxi : e.length=s.length+1 := by omega
    apply level h.least free h.outer (by omega) live maxi a
    intro d
    have f := (peaks h.least free).1 (by omega) h.outer a maxi
    have flat : Flat _ _ _ _ _ _ _ _ := ⟨h,free,maxi,same,d,f⟩
    exact test.flat flat quiet (turnFlat flat (quietShield quiet))
  exact level h.least free h.inner (by omega) live (by omega) h.act
    (faster h.clock ⟨_,_,a⟩)

theorem byThree (test : ThreeTests) :
    ¬ Complete (LastBlock.basis rule) := SingleRightFilter.fourth (threeExclude test)


theorem restrictFree (no : ¬Encounter N) (le : n≤N) : ¬Encounter n := by
  rintro ⟨_,_,_,_,_,_,_,_,lt,w,g,a⟩
  exact no ⟨_,_,_,_,_,_,_,_,by omega,w,g,a⟩

theorem restrictExtra (no : ¬Extra N) (le : n≤N) : ¬Extra n := by
  rintro ⟨_,_,_,_,_,_,_,_,_,lt,w,g,a⟩
  exact no ⟨_,_,_,_,_,_,_,_,_,by omega,w,g,a⟩

theorem cornerOf (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Extra N)
    (lt : i+j<N) (w : EvenWalk t e s i) (b : Pending B D l t s j)
    (early : Before t s i) :
    ∃ o y v, s=t::o ∧ Corner t y v B o j D ∧ SingleRightFilter.Guard t := by
  obtain rfl := emptyTail quiet lt w b
  have pulse : Pulse B D t s j := pulsePending no free quiet (by omega) b (e:=s) rfl
  obtain ⟨_,a⟩ := pendingOn b
  have g := stemGuard (pulseStem pulse)
  obtain ⟨_,_,_,u⟩ := shift no (by omega) g w a
  rcases separatePulse pulse with h|h
  · exact (noEarlyWalk free lt w h).elim
  have meet : Meeting B D _ _ _ _ i j _ _ :=
    ⟨fun q => no (grow q (by omega)),restrictFree free (by omega),
      restrictExtra quiet (by omega),early,w,b,h,u⟩
  obtain ⟨rfl,rfl⟩ := onlyPush meet
  obtain ⟨_,_,c⟩ := lastContact meet
  exact ⟨_,_,_,rfl,c,g⟩

/-- Retain the extra peak on the exact output of the bottom certificate.
Even if this peak itself has no unary head, it composes on z. -/
theorem noExtended (no : ¬Earn N) (free : ¬Encounter N) : ¬Extra N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rintro ⟨l,t,e,s,i,j,B,D,k,lt,w,b,h⟩
    have quiet := ih _ lt (fun q => no (grow q (by omega))) (restrictFree free (by omega))
    have early : Before t s i := fun _ y => quiet ⟨_,_,_,_,_,_,_,_,_,by omega,y,b,h⟩
    obtain ⟨_,_,_,_,d,p,a⟩ := h
    have := peakCost p
    obtain ⟨_,_,_,_,corner,_⟩ :=
      cornerOf (fun q => no (grow q (Nat.le_of_lt lt))) (restrictFree free (by omega))
        quiet (by omega) w b early
    obtain ⟨_,_,_,_,_,_,le,f,len,v,_⟩ := cornerTest corner
    have joined := (peaks no free).2 (by omega) v p a
    have dead := plainDead (plainOnPeak no free (by omega) f
      (by rw [List.length_cons,len]) joined a)
    obtain ⟨_,act⟩ := pendingOn b
    exact dead ⟨_,_,act⟩

end FrontierResearch.SingleLinked1215
