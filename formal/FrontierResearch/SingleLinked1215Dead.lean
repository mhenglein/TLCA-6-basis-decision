import FrontierResearch.SingleLinked1215Shorten

/-! Only a dead, unguarded and nonconstant square can survive the outer branch. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)
open SingleTimeBase renaming trans → combine

/-- The new zeros have a strict comparison of triples. In
particular the second slot cannot simply act as K. -/
structure DeadEnd (x z : Raw) (N : Nat) : Prop where
  unpaid : ¬Pays z
  different : ¬Acts z .k
  delay : Later rule (R x) (R (.u ⋄ x ⋄ z))
  first : Live rule x
  data : ∃ r m, BothZero (.u ⋄ x ⋄ z) r (N-1) ∧ On rule (.u ⋄ x ⋄ z) r m

theorem downDead (no : ¬Earn N) (le : j<N)
    (dead : ¬Live rule z) (guard : Guard t)
    (u : Pass rule t (y ⋄ z) (R z::e) s j) (len : e.length=s.length)
    (a : On rule (y ⋄ z) s m) (d : Path rule y (.u ⋄ x))
    (fast : After rule (R x) (.u ⋄ y ⋄ t ⋄ z)) :
    Later rule (R x) (R (.u ⋄ x ⋄ z)) := by
  have gone := no_ap dead (no_ap dead dead)
  have ahead := locked no (by omega) guard u a (by rw [List.length_cons,len])
  intro _ _ h
  obtain ⟨_,_,b,l⟩ := fast h
  obtain ⟨_,rfl,r⟩ := take fire l
  rcases parts r with w|⟨_,_,_,_,_,bad⟩
  · obtain ⟨_,_,hi,p⟩ := ahead.1 w
    obtain ⟨_,_,k,f⟩ := preparedAfter (prepareR (pack (SingleSuffix.left d _))) p
    exact ⟨_,_,by omega,f⟩
  exact (gone ⟨_,_,bad⟩).elim

theorem deadFromLoss (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    (head : Path rule p (.u ⋄ y ⋄ t)) (guard : Guard t)
    (path : Path rule y (.u ⋄ x)) (h : OuterLoss x p s r k N)
    (live : Live rule (R x)) : DeadEnd x (Q p) N := by
  obtain ⟨e,_,_,rfl,lt,src,a,unpaid⟩ := onlyLeft no free quiet head guard path h
  have tier : Tier p (Q p::e) k := ⟨_,_,_,_,Nat.le_refl _,h.peak,a⟩
  obtain ⟨_,_,le,f,u⟩ := tierPath (t:=Q p) (s:=e) head tier
  obtain ⟨_,_,_,cost,v,len,b⟩ := tierPair u
  obtain ⟨_,act⟩ := tierOn b
  have late : Later rule (R x) (R (.u ⋄ x ⋄ Q p)) :=
    downDead no (by omega) (fun l => unpaid (.inr l)) guard v len.symm
      (.left act) path (quickFold h.clock f)
  obtain ⟨_,_,_,zeros,active⟩ := beforeZeros no free (by omega) (moveSource src f)
    guard v len.symm (.left act) path
  have diff : ¬Acts (Q p) .k := by
    intro acts
    apply no_loop _ live
    intro _ _ h
    obtain ⟨_,_,l,q⟩ := late h
    obtain ⟨_,_,i,h'⟩ := shorterTriple acts q
    exact ⟨_,_,by omega,h'⟩
  exact ⟨unpaid,diff,late,⟨_,_,a⟩,_,_,bothSmaller zeros (by omega),active⟩


/-- Tests required at the two alternatives. The same x has a
neutral self pass and occurs in the last two unary slots.
The smaller shield must itself be supplied by induction. -/
structure Remaining (x t : Raw) (N : Nat) : Prop where
  seen : ∃ e s i m, i<N ∧ Pass rule x x e s i ∧ e.length=s.length ∧
    On rule x s m ∧ ahead x x ∧ Live rule (R x)
  conditions : ∃ e l i j k y v r, i+j<N ∧ Shift t e (t::l) l i k 0 ∧
    Corner t y v x l j r ∧ Guard t ∧ Path rule y (.u ⋄ x) ∧
    After rule (R x) (Q t) ∧ ∃ s b, ¬Deep x (v ⋄ t) s r b N →
      OuterLoss x (v ⋄ t) s r b N ∧ DeadEnd x (Q (v ⋄ t)) N

def RemainingTest :=
  ∀ {x t N}, ¬Earn N → ¬Encounter N → Shield (N-1) → ¬Remaining x t N

theorem shielding (test : RemainingTest) (no : ¬Earn N) (free : ¬Encounter N) : Shield N := by
  induction N with
  | zero => intro _ _ _ _ _ le;exact (Nat.not_lt_zero _ le).elim
  | succ n ih =>
    have quiet : Shield n := ih (fun u => no (grow u (by omega))) (restrictFree free (by omega))
    intro x e s i m lt self len a clk live t r l e' s' j k le w p
    have high := noExtended no free
    obtain rfl := emptyTail high le w p
    have pulse := pulsePending no free high (by omega) p (e:=s') rfl
    refine ⟨rfl,stemGuard (pulseStem pulse),?_⟩
    intro early
    apply needFastU no free le w p early live
    intro fast
    obtain ⟨_,_,_,_,_,y,v,_,bound,u,c,g,d,h,_⟩ := fast.info
    obtain ⟨_,_,z⟩ := fromVariable no free bound u c d h
    apply test no free quiet (x:=x) (t:=t)
    exact ⟨⟨_,_,_,_,lt,self,len,a,clk,live⟩,_,_,_,_,_,y,v,_,bound,u,c,g,d,h,_,_,fun shallow =>
      ⟨z shallow,deadFromLoss no free quiet (SingleSuffix.left c.first _) g d (z shallow) live⟩⟩

theorem byRemaining (test : RemainingTest) : ∀ N, ¬Earn N := by
  apply noEvent
  intro _ _ _ _ _ _ _ _ h _
  refine classified ?_ h (fun v => notFlat v (shielding test v.least v.earlier))
  intro _ _ _ _ _ _ _ _ _ _ _ p
  exact noJunctionQuiet p (shielding test p.ordinary p.earlier)

theorem closedByRemaining (test : RemainingTest) : ¬Complete (LastBlock.basis rule) :=
  SingleRightFilter.fourth (byRemaining test)

end FrontierResearch.SingleLinked1215
