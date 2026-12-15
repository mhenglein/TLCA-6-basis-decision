import FrontierResearch.SingleLinked1215Regular

/-! A contact ending at K x must pay for activating the triple of x. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)
open SingleTimeBase renaming trans → combine

/-- Activation of the two-slot partial U comes from its slots.
There is no contribution from its external argument. -/
theorem fromSlots (a : On rule (.u ⋄ y ⋄ t) e n) :
    ∃ z l k, k<n ∧ On rule (t ⋄ (y ⋄ z)) l k := by
  rcases parts a with h|⟨_,_,_,rfl,g,w⟩
  · rcases parts h with h|⟨_,_,_,rfl,g,w⟩
    · cases h
    cases casesPass g with
    | step d => cases d
    | u f =>
      exact ⟨_,_,_,by omega,.right f (.left w)⟩
  cases casesPass g with
  | step d => exact (nu d).elim
  | one =>
    exact ⟨_,_,_,by omega,.left w⟩

/-- A constant first slot forces every activation to pay for the
same application, independently of the operand supplied. -/
theorem payConstant (d : Path rule y (.k ⋄ x)) :
    Later rule (.u ⋄ y ⋄ t) (t ⋄ x) := by
  intro e n a
  obtain ⟨z,_,_,lt,g⟩ := fromSlots a
  obtain ⟨_,_,b,h⟩ := preparedAfter (.pair (same _ t) (pack (pathStem (z:=z) d))) g
  exact ⟨_,_,by omega,h⟩

/-- In an earlier computation of Q(t), using the pushed R(t)
would already supply a cheaper computation of Q(t). -/
theorem bypassTriple (a : After rule (Q t) (.u ⋄ v ⋄ p ⋄ t))
    (clock : ahead t t) (b : After rule (p ⋄ (v ⋄ t)) (v ⋄ t)) :
    Later rule (Q t) (v ⋄ t) := by
  intro e n act
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    obtain ⟨_,_,le,w⟩ := a act
    obtain ⟨_,rfl,h⟩ := take fire w
    rcases parts h with x|⟨_,_,_,rfl,_,r⟩
    · obtain ⟨_,_,q,f⟩ := b x
      exact ⟨_,_,by omega,f⟩
    obtain ⟨_,_,q,f⟩ := clock r
    obtain ⟨_,_,k,g⟩ := ih _ (by omega) f
    exact ⟨_,_,by omega,g⟩

theorem cornerDelay (no : ¬Earn N) (free : ¬Encounter N) (le : i+j≤N)
    (sh : Shift t e (t::l) l i k 0) (c : Corner t y v x l j r) :
    Later rule (Q t) (v ⋄ t) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cost,path,u,len,k,_,_,f,h⟩ := c.data
  have a := Active.left (summit k (summit f h))
  have on := SingleFollow.push fire (Active.left (Active.right u a))
  have active := onward path on
  have price := sh.price
  obtain ⟨_,_,_,lt,prev⟩ := sh.next
  have clear := fun {q} (s : Step rule (Q t) q) (bad : Wall t q) =>
    mayEscape ⟨_,_,active⟩ s (.base bad)
  obtain ⟨f',_⟩ := journeyStrip no free (by omega) clear (fromWalk prev) path on
  intro _ _ h
  exact bypassTriple (foldClock f') sh.clock ((upper no (by omega) u a).2 (by omega)).1 h


theorem constantDelay (no : ¬Earn N) (free : ¬Encounter N) (le : i+j≤N)
    (sh : Shift t e (t::l) l i k 0) (c : Corner t y v x l j r) (g : Guard t)
    (d : Path rule y (.k ⋄ x)) : Later rule (Q t) (R x) := by
  obtain ⟨z,_,_,_,_,_,lt,f,len,u,a⟩ := cornerTest c
  have prep := pack (pathStem (z:=z) d)
  obtain ⟨_,_,pass,out,b⟩ := shortPass f (same _ t) prep (sameList _ _)
  obtain ⟨_,_,act⟩ := shortAct prep (.left (summit u a)) out
  obtain ⟨delay,_⟩ := locked no (by omega) g pass act
    (by rw [List.length_cons,len,length out])
  intro _ _ h
  obtain ⟨_,_,p,t₀⟩ := cornerDelay no free le sh c h
  obtain ⟨_,_,q,t₁⟩ := preparedAfter (pack (SingleSuffix.left c.first t)) t₀
  obtain ⟨_,_,b,t₂⟩ := payConstant d t₁
  obtain ⟨_,_,l,t₃⟩ := delay t₂
  exact ⟨_,_,Nat.lt_trans l (Nat.lt_trans b (Nat.lt_of_le_of_lt q p)),t₃⟩

/-- A contact whose square is as fast as R(x) must end with U x.
Choose a shortest incoming walk only for the proof by contradiction. -/
structure FastU (x t : Raw) (N : Nat) : Prop where
  info : ∃ e l i j k y v r, i+j<N ∧ Shift t e (t::l) l i k 0 ∧
    Corner t y v x l j r ∧ Guard t ∧ Path rule y (.u ⋄ x) ∧
    After rule (R x) (Q t) ∧ Live rule (R x)

theorem needFastU (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (w : EvenWalk t e s i) (p : Pending x r l t s j)
    (fast : After rule (R x) (Q t)) (live : Live rule (R x))
    (stop : ¬FastU x t N) : False := by
  induction i using Nat.strongRecOn generalizing e with
  | ind i ih =>
    have early : Before t s i := fun le h => ih _ le (by omega) h
    have quiet := noExtended no free
    obtain rfl := emptyTail quiet lt w p
    have pulse := pulsePending no free quiet (by omega) p (e:=s) rfl
    obtain ⟨_,a⟩ := pendingOn p
    have g := stemGuard (pulseStem pulse)
    obtain ⟨_,_,_,u⟩ := shift no (by omega) g w a
    rcases separatePulse pulse with h|h
    · exact noEarlyWalk free lt w h
    have meet : Meeting x r _ _ _ _ i j _ _ :=
      ⟨fun q => no (grow q (by omega)),restrictFree free (by omega),
        restrictExtra quiet (by omega),early,w,p,h,u⟩
    obtain ⟨rfl,rfl⟩ := onlyPush meet
    obtain ⟨_,_,c⟩ := lastContact meet
    rcases c.base with d|d
    · exact strictReverse (constantDelay no free (by omega) u c g d) live fast
    exact stop ⟨_,_,_,_,_,_,_,_,lt,u,c,g,d,fast,live⟩


def AvoidU :=
  ∀ {x t e s i m N}, ¬Earn N → ¬Encounter N → i<N →
    Pass rule x x e s i → e.length=s.length → On rule x s m →
    ahead x x → Live rule (R x) → ¬FastU x t N

theorem getShield (test : AvoidU) (no : ¬Earn N) (free : ¬Encounter N) : Shield N := by
  intro x _ _ _ _ cost self len act clock live t r l e s i j lt w p
  have quiet := noExtended no free
  have eq := emptyTail quiet lt w p
  subst l
  have pulse := pulsePending no free quiet (by omega) p (e:=s) rfl
  exact ⟨rfl,stemGuard (pulseStem pulse),fun fast =>
    needFastU no free lt w p fast live (test no free cost self len act clock live)⟩

theorem byFastU (test : AvoidU) : ∀ N, ¬Earn N := by
  apply noEvent
  intro _ _ _ _ _ _ _ _ h _
  refine classified ?_ h (fun v => notFlat v (getShield test v.least v.earlier))
  intro _ _ _ _ _ _ _ _ _ _ _ p
  exact noJunctionQuiet p (getShield test p.ordinary p.earlier)

theorem closedByFastU (test : AvoidU) : ¬Complete (LastBlock.basis rule) :=
  SingleRightFilter.fourth (byFastU test)

end FrontierResearch.SingleLinked1215
