import FrontierResearch.SingleLinked1215Series

/-! A nonuniform earlier receiver in a surviving pivot would force another forbidden pair. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- At the first neutral receiver the preceding operators have
already acted as K. The last node itself has a uniform first slot. -/
def UniformEnd (p : Raw) :=
  ∃ c d f, SameAction (.u ⋄ c ⋄ d) p ∧ (f=.k ∨ f=.u) ∧
    Acts c f ∧ ¬Live rule c ∧ Live rule d

theorem fromLast (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j<N) (w : EvenWalk p e s i)
    (f : Fold y p s l j) (h : LastZero y p s l) (a : On rule y l m)
    (prep : Shrink rule y x) :
    ∃ e' l' s' r' u v z d, u+(v+z)≤i+j ∧ DoubleZero x e' l' s' r' u v z d := by
  obtain ⟨_,_,_,_,cost,g,mid,path⟩ := priceLast h a (foldOn f a)
  obtain ⟨_,_,_,len,outer,es⟩ := downstream g w
  obtain ⟨_,_,outer',ss,b⟩ := shortEven (prepareR (preparePath path prep)) outer (sameList _ _)
  obtain ⟨_,_,temp,l',c⟩ := shortEven (same _ _) mid es
  obtain ⟨_,_,inner,l'',d⟩ := shortEven (preparePath path prep) temp ss
  obtain ⟨_,_,act⟩ := shortAct prep a l'
  obtain ⟨_,_,act'⟩ := shortAct (same _ _) act l''
  obtain ⟨_,_,_,_,eq,first,left,second,right⟩ :=
    twoWalks no free (by omega) outer' inner act'
  exact ⟨_,_,_,_,_,_,_,_,by omega,outer',first,second,left,right,act'⟩

theorem lastAlong (u : Fold y p e s i) (v : LastZero y p e s) (w : Fold z y s l j) :
    LastZero z p e l := by
  rcases splitFold w with ⟨d,rfl⟩|⟨_,_,_,_,_,g,w,d⟩
  · exact pursue v d
  exact carry u ⟨_,_,_,_,g,w,d⟩

theorem forceUniform (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (h : Pivot a b x s r k m) (clock : ahead x x) (live : Live rule (R x))
    (le : k<N) (liveA : Live rule a) : UniformEnd a := by
  obtain ⟨_,_,_,_,_,cost,pos,bound,_,_,g,len,_,w⟩ := h.parts
  have lv : Live rule (Q x) := by
    obtain ⟨_,_,a⟩ := live
    obtain ⟨_,_,_,b⟩ := clock a
    exact ⟨_,_,b⟩
  have safe := clearPivot h lv
  rcases locate no free (by omega) g h.active len (weaken h.before) live
      (fun d bad => safe (.pre d bad)) (fromWalk w) with
      ⟨_,_,_,u,_,act⟩|⟨c,d,f,o,mid,n',u,v,loss⟩
  · obtain ⟨_,_,_,_,p,q⟩ := downstream u w
    obtain ⟨_,_,a'⟩ := shortAct (same _ _) act q
    exact (unaryNoWalk p a' (.inr .done)).elim
  rcases loss.stripped with ⟨same,_⟩|last
  · exact ⟨_,_,_,same,loss.choice,loss.uniform,loss.dead,
      (livePair (sameLive same liveA)).resolve_left loss.dead⟩
  have price := loss.cost
  have last' := pursue last (.more fire .done)
  have clear := fun b => safe (foldFence loss.descent b)
  have peak := (peaks no free).1 (by omega) loss.finish h.active loss.top
  rcases neutralBand no free (pivotCalm quiet le h clock live) (l:=[]) (by omega) loss.receiver loss.length.symm
      (.one peak (lossShape loss)) h.active (Wall.core (.feed .root)) clear
      (quickFold (weaken h.before) loss.descent) with
      y|⟨_,_,_,_,eq,paths,y,act⟩
  · exact (noBack h clock (.join loss.descent y) .done).elim
  have comb := Fold.join loss.descent y
  rcases paths with path|path
  · exact (noBack h clock comb
      (SingleArity.trans (SingleSuffix.left path _) (.more .k .done))).elim
  have v' := lastAlong loss.descent last' y
  obtain ⟨_,_,_,_,_,_,_,_,lim,dbl⟩ :=
    fromLast no free (by omega) w comb v' act (prepareR (pack path))
  exact (noUnarySquare no free quiet ⟨_,_,h.active⟩ (by omega) dbl).elim

end FrontierResearch.SingleLinked1215
