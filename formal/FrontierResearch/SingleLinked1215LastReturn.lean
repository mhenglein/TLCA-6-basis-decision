import FrontierResearch.SingleLinked1215TwoInputs

/-! The last lift need only enter a term reducing to the first-slot application. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleArity renaming trans → chase
open SingleTimeBase renaming trans → combine

/-- A path back is impossible because the triple is strictly faster.
A return using another lift is impossible by the ordinary clock. -/
theorem noBackTwo (early : Later rule (R x) (a ⋄ x))
    (deep : Later rule (R x) (R (a ⋄ x))) (live : Live rule (a ⋄ x)) (outer : Live rule (R x))
    (v : Fold p (a ⋄ x) l e n) (ret : Path rule p x) : False := by
  rcases endFold v with ⟨path,_⟩|⟨_,_,_,_,d,_,p⟩
  · have inner : Live rule (R (a ⋄ x)) := by
      obtain ⟨_,_,w⟩ := outer
      obtain ⟨_,_,_,g⟩ := deep w
      exact ⟨_,_,g⟩
    exact strictReverse deep inner (preparedAfter (prepareR (pack (chase path ret))))
  exact strictReverse early live
    (combine d (preparedAfter (prepareR (pack (chase p ret)))))


/-- Do not assume an eligible receiver. The two comparisons and
a prepared incoming walk suffice to pin down both the operator
and what its application prepares to. -/
theorem insideLast (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (calm : Calm x N) (lt : i+j<N) (live : Live rule (R x)) (liveA : Live rule a)
    (safe : ¬Fence x (a ⋄ x) 0) (early : Later rule (R x) (a ⋄ x))
    (deep : Later rule (R x) (R (a ⋄ x)))
    (w : EvenWalk (a ⋄ x) e s i) (g : Pass rule a x s r j)
    (len : s.length=r.length) (act : On rule x r m) :
    UniformEnd a ∧ Shrink rule (a ⋄ x) (R (.u ⋄ x)) := by
  have alive : Live rule (a ⋄ x) := ⟨_,_,.right g act⟩
  rcases locate no free (by omega) g act len (weaken early) live
      (fun d bad => safe (.pre d bad)) (fromWalk w) with
      ⟨_,_,_,u,_,act'⟩|⟨c,d,f,o,mid,n',u,v,loss⟩
  · obtain ⟨_,_,_,_,p,q⟩ := downstream u w
    obtain ⟨_,_,a'⟩ := shortAct (same _ _) act' q
    exact (unaryNoWalk p a' (.inr .done)).elim
  have price := loss.cost
  have clear := fun b => safe (foldFence loss.descent b)
  have peak := (peaks no free).1 (by omega) loss.finish act loss.top
  rcases neutralBand no free calm (l:=[]) (by omega) loss.receiver loss.length.symm
      (.one peak (lossShape loss)) act (Wall.core (.feed .root)) clear
      (quickFold (weaken early) loss.descent) with
      y|⟨_,_,_,_,eq,paths,y,on⟩
  · exact (noBackTwo early deep alive live (.join loss.descent y) .done).elim
  have comb := Fold.join loss.descent y
  rcases paths with path|path
  · exact (noBackTwo early deep alive live comb
      (chase (SingleSuffix.left path _) (.more .k .done))).elim
  have prep := prepareR (pack path)
  have un : UniformEnd a := by
    rcases loss.stripped with ⟨same,_⟩|last
    · exact ⟨_,_,_,same,loss.choice,loss.uniform,loss.dead,
        (livePair (sameLive same liveA)).resolve_left loss.dead⟩
    have late := lastAlong loss.descent (pursue last (.more fire .done)) y
    obtain ⟨_,_,_,_,_,_,_,_,lim,dbl⟩ :=
      fromLast no free (by omega) w comb late on prep
    exact (noUnarySquare no free quiet ⟨_,_,act⟩ (by omega) dbl).elim
  rcases liftDouble no free (by omega) w comb on prep with
    head|⟨_,_,_,_,_,_,_,_,lim,_,dbl⟩
  · exact ⟨un,preparePath head prep⟩
  exact (noUnarySquare no free quiet ⟨_,_,act⟩ (by omega) dbl).elim


/-- Keep the original walk and the original input of the self
pass for the peak. Use the prepared lists only in insideLast. -/
theorem lastPeak (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (lt : i+j+1<N) (head : x=.u ⋄ a ⋄ b)
    (f : Pass rule b (a ⋄ x) (R x::e) s i) (len : e.length=s.length)
    (g : Pass rule a x s r j) (eq : s.length=r.length) (act : On rule x r m)
    (clock : ahead x x) (live : Live rule (R x)) (liveA : Live rule a)
    (last : LastZero (a ⋄ x) (b ⋄ (a ⋄ x) ⋄ R x) e s) :
    UniformEnd a ∧ Tier (Q x) e (i+j+1) := by
  have self : Pass rule x x e r (i+(j+0)+1) := by
    rw [head] at f g ⊢
    exact .two (.left (.right f (.right g .here)))
  have calm : Calm x N := by
    intro _ _ _ _ _ _ _ cost w p
    exact quiet (by omega) self (len.trans eq) act clock live cost w p
  have step : Step rule (Q x) (b ⋄ (a ⋄ x) ⋄ R x) := by
    rw [head]
    exact fire
  have active := Active.right g act
  have side : Clear x (.u ⋄ a ⋄ b) := by
    rw [← head]
    exact fun st => mayEscape ⟨_,_,.right self act⟩ st
  have safe := noInnerWall no (by omega) side f active (by omega)
  have early : Later rule (R x) (a ⋄ x) :=
    below (show ahead (.u ⋄ a ⋄ b) x from by rw [← head];exact clock)
      ((upper no (by omega) f active).2 (by rw [List.length_cons];omega)).1
  obtain ⟨p,l,d,c,price,u,w,ret⟩ := priceLast last active (.left (.right f active))
  have deep : Later rule (R x) (R (a ⋄ x)) := by
    intro _ _ q
    obtain ⟨_,_,le,on⟩ := clock q
    obtain ⟨_,_,hi,y⟩ := before step (combine (foldClock u)
      (preparedAfter (prepareR (pack ret)))) on
    exact ⟨_,_,by omega,y⟩
  obtain ⟨_,_,w',s',le⟩ := shortEven (pack ret) w (sameList _ _)
  obtain ⟨_,_,g',r',le'⟩ := shortPass g (same _ _) (same _ _) s'
  obtain ⟨_,_,act'⟩ := shortAct (same _ _) act r'
  obtain ⟨un,prep⟩ := insideLast no free quiet calm (by omega) live liveA safe early deep
    w' g' ((length s').symm.trans (eq.trans (length r'))) act'
  obtain ⟨_,way⟩ := countPath ret s
  obtain ⟨_,_,_,pr,first,hi,exit⟩ := forcedFirst no free quiet (by omega)
    w (foldOn way active) ⟨_,_,act⟩ (preparePath ret prep)
  have yes := exitActive exit (foldOn way active)
  have top := (peaks no free).1 (by omega) first yes hi
  obtain ⟨_,_,b⟩ := unfoldPeak free (by omega) u top yes
  exact ⟨un,_,_,_,_,by omega,.step step b,yes⟩


/-- No guard is required on b here. Uniformity of a gives an
actual peak at a (Q x), to which the receiver can be joined. -/
theorem firstPeak (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (f : Pass rule (.u ⋄ a ⋄ b) v e s i) (len : e.length=s.length)
    (h : Tier v s j) (un : UniformEnd a) (live : Live rule a) :
    Tier (.u ⋄ a ⋄ b ⋄ v) e (i+j) := by
  obtain ⟨_,_,_,_,price,w,on⟩ := h
  have act := summit w on
  cases casesPass f with
  | step d => exact (stuckU d).elim
  | @inner _ _ _ _ mid _ _ _ g u =>
    have hi := (upper no (by omega) g (.right u act)).1
    rw [List.length_cons] at hi
    have low := (upper no (by omega) u act).1
    have ne : mid.length ≠ s.length+1 := fun eq =>
      plainDead (plainOnPeak no free (by omega) u eq w on) live
    obtain ⟨_,_,_,same,op,model,_,receiver⟩ := un
    obtain ⟨_,_,_,_,le,k,t⟩ := regularTier no free (by omega) u (by omega)
      w on live same op model receiver
    have top := (peaks no free).1 (by omega) g (summit k t)
      (by rw [List.length_cons];omega)
    have join := (peaks no free).2 (by omega) top k t
    exact ⟨_,_,_,_,by omega,.step fire join,t⟩
  | @endBlock _ _ _ _ mid _ _ _ g u =>
    have hi := (upper no (by omega) g (along u act)).1
    have low := walkUpper no (by omega) u act
    have ne : mid.length ≠ s.length := fun eq =>
      free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,u,eq⟩,w,on⟩
    have top := (peaks no free).1 (by omega) g (along u act) (by omega)
    exact ⟨_,_,_,_,by omega,.step fire top,along u act⟩

end FrontierResearch.SingleLinked1215
