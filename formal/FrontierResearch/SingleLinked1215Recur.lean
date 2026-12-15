import FrontierResearch.SingleLinked1215Corner

/-! The pivot forces a further triple even when its first slot is a different term. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleArity renaming trans → chase
open SingleTimeBase renaming trans → passAlong

theorem clearPivot (h : Pivot a b x s r k m) (live : Live rule (Q x)) :
    ¬Fence x (a ⋄ x) 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,f,_⟩ := h.parts
  have ne : R (a ⋄ x) ≠ Q x := by
    intro eq
    unfold R Q at eq
    injection eq with eq _
    exact Nat.lt_irrefl _ (eq ▸ larger (t:=x) (p:=a ⋄ x) .right0)
  exact fun bad => (clearDescent live f (.inl rfl)).resolve_left ne (fenceR bad)

theorem noBack (h : Pivot a b x s r k m) (clock : ahead x x)
    (v : Fold p (a ⋄ x) l e n) (ret : Path rule p x) : False := by
  rcases endFold v with ⟨path,_⟩|⟨_,_,_,_,d,_,p⟩
  · exact noPivotReturn h clock (pack (chase path ret))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,g,_⟩ := h.parts
  exact strictReverse h.before ⟨_,_,Active.right g h.active⟩
    (passAlong d (preparedAfter (prepareR (pack (chase p ret)))))

/-- In both types of pivot the neutral pass must land at R(v), with
v reducing to U x. The end of the fold can still depend on the list. -/
theorem pivotCalm (quiet : Shield N) (le : k<N) (h : Pivot a b x s r k m)
    (clock : ahead x x) (live : Live rule (R x)) : Calm x N := by
  obtain ⟨_,_,i,j,_,cost,_,_,f,top,g,len,_⟩ := h.parts
  have head := h.head
  have self : Pass rule x x s r (i+(j+0)+1) := by
    rw [head] at f g ⊢
    exact .two (.left (.right f (.right g .here)))
  intro _ _ _ _ _ _ _ lt w v
  exact quiet (by omega) self (top.trans len) h.active clock live lt w v

theorem pivotLanding (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (h : Pivot a b x s r k m) (clock : ahead x x) (live : Live rule (R x))
    (price : k<N) (le : n<N) (u : Pass rule a x l r n) (len : l.length=r.length)
    (w : EvenWalk (a ⋄ x) e l i) :
    ∃ v o d c, d+c=n ∧ Path rule v (.u ⋄ x) ∧ Fold (R v) (a ⋄ x) l o d ∧
      On rule (R v) o (c+m) := by
  have lv : Live rule (Q x) := by
    obtain ⟨_,_,a⟩ := live
    obtain ⟨_,_,_,b⟩ := clock a
    exact ⟨_,_,b⟩
  have safe := clearPivot h lv
  rcases locate no free (by omega) u h.active len (weaken h.before) live
      (fun d bad => safe (.pre d bad)) (fromWalk w) with ⟨_,_,_,g,_,act⟩|⟨_,_,_,_,_,_,_,_,loss⟩
  · obtain ⟨_,_,_,_,p,q⟩ := downstream g w
    obtain ⟨_,_,a'⟩ := shortAct (same _ _) act q
    exact (unaryNoWalk p a' (.inr .done)).elim
  rcases bandFromLoss no free (pivotCalm quiet price h clock live) le lv loss
      (.inr safe) h.active (weaken h.before) with
    v|⟨_,_,_,_,cost,path,g,z⟩
  · exact (noBack h clock v .done).elim
  rcases path with d|d
  · exact (noBack h clock g (chase (SingleSuffix.left d _) (.more .k .done))).elim
  exact ⟨_,_,_,_,cost,d,g,z⟩


/-- A pair of successive neutral walks survives simultaneous
preparation of all copies of their subject. -/
theorem prepareDouble (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (u : EvenWalk (R p) e l i) (v : EvenWalk p l s j) (act : On rule p s m)
    (d : Shrink rule p q) :
    ∃ e' l' s' r' a b c f, a+(b+c)≤i+j ∧ f≤m ∧ DoubleZero q e' l' s' r' a b c f := by
  obtain ⟨_,_,outer,y,h⟩ := shortEven (prepareR d) u (sameList _ _)
  obtain ⟨_,_,inner,z,k⟩ := shortEven d v y
  obtain ⟨_,b,active⟩ := shortAct d act z
  obtain ⟨_,_,_,_,eq,first,left,second,right⟩ :=
    twoWalks no free (by omega) outer inner active
  exact ⟨_,_,_,_,_,_,_,_,by omega,b,outer,first,second,left,right,active⟩

/-- If a fold does not come from the pure head path, its last lift
and the preceding walk force the two zeros after preparation. -/
theorem liftDouble (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (u : EvenWalk p e l i) (f : Fold v p l s j) (act : On rule v s m)
    (prep : Shrink rule v q) :
    Path rule p v ∨
    ∃ e' l' s' r' a b c d, a+(b+c)≤i+j ∧ d≤m ∧ DoubleZero q e' l' s' r' a b c d := by
  rcases splitFold f with ⟨path,_⟩|⟨_,_,_,_,cost,h,w,path⟩
  · exact .inl path
  obtain ⟨_,_,_,le,outer,g⟩ := downstream h u
  obtain ⟨_,_,middle,y,b⟩ := shortEven (same _ _) w g
  obtain ⟨_,_,outer',g',h'⟩ := shortEven (prepareR (preparePath path prep)) outer (sameList _ _)
  obtain ⟨_,_,inner,z,d⟩ := shortEven (preparePath path prep) middle g'
  obtain ⟨_,lb,a⟩ := shortAct prep act y
  obtain ⟨_,lc,active⟩ := shortAct (same _ _) a z
  obtain ⟨_,_,_,_,eq,first,left,second,right⟩ :=
    twoWalks no free (by omega) outer' inner active
  exact .inr ⟨_,_,_,_,_,_,_,_,by omega,by omega,outer',first,second,left,right,active⟩

end FrontierResearch.SingleLinked1215
