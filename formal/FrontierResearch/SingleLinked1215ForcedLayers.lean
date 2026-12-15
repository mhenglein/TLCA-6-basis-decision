import FrontierResearch.SingleLinked1215LastReturn

/-! On the last self input the blocked action must be a nonempty chain. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- A restriction on the second slot of any two quiet zeros.
No guards on either slot are assumed. -/
theorem layersOrK (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule x) (u : BothZero (.u ⋄ x ⋄ z) r N)
    (act : On rule (.u ⋄ x ⋄ z) r m) :
    Acts z .k ∨ (Layers z ∧ Acts (R (x ⋄ (.u ⋄ x ⋄ z))) .k ∧
      ¬Live rule (R (x ⋄ (.u ⋄ x ⋄ z))) ∧ KForm (R (x ⋄ (.u ⋄ x ⋄ z)))) := by
  obtain ⟨e,s,i,j,cost,front,l₁,self,l₂,stop⟩ := u
  have q := Active.right self act
  have clock : ahead (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z) :=
    ((upper no (by omega) front q).2 (Nat.le_of_eq l₁.symm)).1
  have alive : Live rule (R (.u ⋄ x ⋄ z)) := ⟨_,_,.right front q⟩
  obtain ⟨o,b,d,price,f,g,_,fast⟩ := enterPair no (by omega) clock alive self l₂ act
  have hi := (upper no (by omega) f (.right g act)).1
  rw [List.length_cons] at hi
  have low := (upper no (by omega) g act).1
  have ne : o.length ≠ r.length+1 := fun eq =>
    maxDead no free (by omega) g act eq fast alive live
  have clear : ¬Wall (.u ⋄ x ⋄ z)
      (z ⋄ (x ⋄ (.u ⋄ x ⋄ z)) ⋄ R (.u ⋄ x ⋄ z)) :=
    fun bad => mayEscape ⟨_,_,q⟩ fire (.base bad)
  rcases payThree no free (by omega) f (.right g act) (by omega)
      (.core (.feed .root)) clear with k|last|layers
  · exact .inl k.acts
  · obtain ⟨un,high⟩ := lastPeak no free quiet (by omega) rfl f (by omega) g
      (by omega) act clock alive live last
    rw [price] at stop
    exact (stop (firstPeak no free (by omega) front l₁ high un live)).elim
  exact .inr layers

structure Pattern (x z : Raw) (N : Nat) extends DeadEnd x z N where
  shape : Layers z
  uniform : Acts (R (x ⋄ (.u ⋄ x ⋄ z))) .k
  blocked : ¬Live rule (R (x ⋄ (.u ⋄ x ⋄ z)))
  strictK : KForm (R (x ⋄ (.u ⋄ x ⋄ z)))
  returned : Path rule (Q (.u ⋄ x ⋄ z)) (x ⋄ (.u ⋄ x ⋄ z))

theorem forcedLayers (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    (h : DeadEnd x z N) : Pattern x z N := by
  obtain ⟨_,_,u,act⟩ := h.data
  obtain ⟨shape,model,dead,form⟩ := (layersOrK (fun w => no (grow w (by omega)))
    (restrictFree free (by omega)) quiet h.first u act).resolve_left h.different
  exact ⟨h,shape,model,dead,form,.more fire (layersReturn shape model _)⟩


/-- The square z z reaches a term with R(z) as the active
receiver. Hence no term in the wall of z can activate. -/
theorem layerWall (h : Layers z) (w : Wall z p) (act : On rule p e n) : False := by
  have path : ∃ c, Path rule (Q z) (.u ⋄ (c ⋄ z) ⋄ R z) := by
    cases h with | base _ f | add _ f => exact ⟨_,f z⟩
  obtain ⟨c,d⟩ := path
  generalize start : Q z=q at d
  cases d with
  | done =>
    unfold Q at start
    injection start with _ bad
    exact (bigger (p:=z) (Nat.le_refl _)).2.1 bad
  | more st f =>
    subst q
    exact cycle st (pathWall f (.u (.core (.feed .root)))) w (SingleTwinSim.pack act)

theorem intoDouble (no : ¬Earn N) (free : ¬Encounter N) (le : i+j<N)
    (src : Source (t ⋄ v ⋄ R z) e i) (guard : SingleRightFilter.Guard t)
    (f : Pass rule t v (R z::e) s j) (len : e.length=s.length)
    (a : On rule v s m) (h : Layers z) (prep : Shrink rule v x) :
    ∃ e' l' s' r' u b c d, u+(b+c)≤i+j ∧ DoubleZero x e' l' s' r' u b c d := by
  have clear : ¬Wall z (t ⋄ v ⋄ R z) :=
    fun w => layerWall h w (.left (.right f a))
  obtain ⟨_,_,_,_,price,p,inner⟩ := lockedFold no free (by omega) (.inl guard)
    f a len (.core (.feed .root)) clear
  obtain ⟨_,_,_,_,_,cost,w,fold⟩ := moveSource src p
  obtain ⟨_,_,_,le₁,outer,s'⟩ := downstream fold w
  obtain ⟨_,_,inner',r',le₂⟩ := shortEven (same _ _) inner s'
  obtain ⟨_,_,a'⟩ := shortAct (same _ _) a r'
  obtain ⟨_,_,_,_,_,_,_,_,le₃,_,u⟩ :=
    prepareDouble no free (by omega) outer inner' a' prep
  exact ⟨_,_,_,_,_,_,_,_,by omega,u⟩


/-- The activated square prepares to the first-slot application.
Its own triple cannot supply an X at any cost. -/
theorem deadTop (h : Pattern x z N) :
    ¬Live rule (R (Q (.u ⋄ x ⋄ z))) := by
  rintro ⟨_,_,a⟩
  obtain ⟨_,_,_,act⟩ := preparedAfter (prepareR (pack h.returned)) a
  exact h.blocked ⟨_,_,act⟩

theorem doublePattern (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    (head : Path rule p (.u ⋄ y ⋄ t)) (guard : SingleRightFilter.Guard t)
    (path : Path rule y (.u ⋄ x)) (h : OuterLoss x p s r k N)
    (pat : Pattern x (Q p) N) :
    ∃ e' l' s' r' u b c d, u+(b+c)<N-1 ∧
      DoubleZero (.u ⋄ x ⋄ Q p) e' l' s' r' u b c d := by
  obtain ⟨e,_,_,rfl,lt,src,a,_⟩ := onlyLeft no free quiet head guard path h
  have tier : Tier p (Q p::e) k := ⟨_,_,_,_,Nat.le_refl _,h.peak,a⟩
  obtain ⟨_,_,le,f,u⟩ := tierPath (t:=Q p) (s:=e) head tier
  obtain ⟨_,_,_,cost,v,len,b⟩ := tierPair u
  obtain ⟨_,act⟩ := tierOn b
  have begin := moveSource (moveSource src f) (Fold.step fire .here)
  obtain ⟨_,_,_,_,_,_,_,_,price,dbl⟩ :=
    intoDouble no free (by omega) begin guard v len.symm (.left act) pat.shape
      (pack (SingleSuffix.left path _))
  obtain ⟨_,_,_,_,bound,g,_⟩ := b
  have := peakCost g
  exact ⟨_,_,_,_,_,_,_,_,by omega,dbl⟩


/-- The dead triple fixes the gains in the first pass as well.
Both applications by the live operator x are neutral. -/
theorem neutralBeforeDead (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i<N) (live : Live rule x) (dead : ¬Live rule (R v))
    (f : Pass rule (.u ⋄ x ⋄ z) v e s i) (len : e.length=s.length)
    (a : On rule v s m) :
    ∃ l b c, b+c+1=i ∧ Pass rule z (x ⋄ v) (R v::e) l b ∧
      e.length=l.length ∧ Pass rule x v l s c ∧ l.length=s.length := by
  cases casesPass f with
  | step d => exact (stuckU d).elim
  | endBlock _ w => exact (dead ⟨_,_,along w a⟩).elim
  | @inner _ _ _ _ mid _ _ _ g h =>
    have hi := (upper no (by omega) g (.right h a)).1
    rw [List.length_cons] at hi
    have low := (upper no (by omega) h a).1
    have ne : mid.length ≠ s.length+1 := by
      intro eq
      obtain ⟨_,_,_,w⟩ := paysWalk no free (by omega) (.inr live) h a eq
      exact dead (walkLive w a)
    exact ⟨_,_,_,rfl,g,by omega,h,by omega⟩

/-- All the following restrictions are imposed on one receiver z
and a common x. The first maximal passage starts with R(Q(Y)). -/
structure LayerCase (x z : Raw) (N : Nat) : Prop where
  pat : Pattern x z N
  data : ∃ e l s r i j k m, i+(j+k)<N-1 ∧
    DoubleZero (.u ⋄ x ⋄ z) e l s r i j k m ∧
    ∃ o b c, b+c+1=j ∧ Pass rule z (x ⋄ Q (.u ⋄ x ⋄ z)) (R (Q (.u ⋄ x ⋄ z))::l) o b ∧
      l.length=o.length ∧ Pass rule x (Q (.u ⋄ x ⋄ z)) o s c ∧ o.length=s.length

theorem patternOfLoss (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    (head : Path rule p (.u ⋄ y ⋄ t)) (guard : SingleRightFilter.Guard t)
    (path : Path rule y (.u ⋄ x)) (h : OuterLoss x p s r k N)
    (dead : DeadEnd x (Q p) N) : LayerCase x (Q p) N := by
  have pat := forcedLayers no free quiet dead
  obtain ⟨_,_,_,_,_,_,_,_,lt,d⟩ := doublePattern no free quiet head guard path h pat
  exact ⟨pat,_,_,_,_,_,_,_,_,lt,d,neutralBeforeDead no free (by omega)
    dead.first (deadTop pat) d.first d.left (.right d.second d.act)⟩

def LayerTest :=
  ∀ {x t y v N s r k}, ¬Earn N → ¬Encounter N → Shield (N-1) →
    Sole x t N → Path rule v (.u ⋄ y) → Path rule y (.u ⋄ x) →
    OuterLoss x (v ⋄ t) s r k N → ¬LayerCase x (Q (v ⋄ t)) N

theorem onlyLayers (test : LayerTest) : SoleTest := by
  intro x t N no free quiet u
  obtain ⟨_,_,_,_,_,_,_,_,_,_,corner,guard,path,_,_,_,loss,dead⟩ := u.route
  exact test no free quiet u corner.first path loss
    (patternOfLoss no free quiet (SingleSuffix.left corner.first _) guard path loss dead)

theorem fullByLayers (test : LayerTest) (n : Nat) : ¬Full n := fullBySole (onlyLayers test) n

theorem closedByLayers (test : LayerTest) : ¬Complete (LastBlock.basis rule) :=
  closedBySole (onlyLayers test)

end FrontierResearch.SingleLinked1215
