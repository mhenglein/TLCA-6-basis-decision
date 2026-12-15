import SingleLinked1215TwoLevels

/-! A surviving pivot gives a pure path and a peak on the square. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


theorem noPreparedZeros (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (lt : i+j<N) (f : Pass rule y (Q y) e s i) (g : Pass rule y y s r j)
    (l₁ : e.length=s.length) (l₂ : s.length=r.length) (act : On rule y r m)
    (live : Live rule x) (prep : Shrink rule y (R (.u ⋄ x))) : False := by
  obtain ⟨_,_,front,u,c⟩ := shortPass f prep (.pair prep prep) (sameList _ _)
  obtain ⟨_,_,self,v,d⟩ := shortPass g prep prep u
  obtain ⟨_,_,a⟩ := shortAct prep act v
  have q := Active.right self a
  have clock : ahead (R (.u ⋄ x)) (R (.u ⋄ x)) := ((upper no (by omega) front q).2 (Nat.le_of_eq ((length u).symm.trans l₁.symm))).1
  exact noSelfA no free quiet live (by omega) self ((length u).symm.trans (l₂.trans (length v)))
    a clock ⟨_,_,.right front q⟩

theorem forcedFirst (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (lt : i<N) (u : EvenWalk y e s i) (act : On rule y s m)
    (live : Live rule x) (prep : Shrink rule y (R (.u ⋄ x))) :
    ∃ l j k, j+k=i ∧ Pass rule y (Q y) e l j ∧ e.length=l.length+1 ∧
      ExitSquare y l s k := by
  rcases gateCases no (by omega) u act with
    ⟨_,_,_,eq,f,g,h⟩|⟨_,_,_,rfl,f,l₁,g,l₂⟩|⟨_,_,_,rfl,_,_,g,h⟩
  · exact ⟨_,_,_,eq.symm,f,g,h⟩
  · exact (noPreparedZeros no free quiet lt f g l₁ l₂ act live prep).elim
  exact (noSame no free (by omega) g act h).elim

/-- The square, despite passing neutrally, reduces to a term
with a maximal certificate on the very input of the self pass. -/
structure Reversal (a x : Raw) (s : List Raw) (k : Nat) : Prop where
  prepare : Shrink rule (a ⋄ x) (R (.u ⋄ x))
  path : Path rule (Q x) (R (a ⋄ x))
  high : ∃ l j m, j≤k ∧ Peak (Q (a ⋄ x)) (Q x) s l j ∧ On rule (Q (a ⋄ x)) l m

theorem reversal (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (h : Pivot a b x s r k m) (clock : ahead x x) (live : Live rule (R x))
    (le : k<N) : Reversal a x s k := by
  obtain ⟨_,_,_,_,_,cost,pos,bound,_,_,g,len,f,w⟩ := h.parts
  obtain ⟨_,_,_,_,price,path,u,act⟩ := pivotLanding no free quiet h clock live (by omega) g len w
  have step := prepareR (pack path)
  have active : Live rule x := ⟨_,_,h.active⟩
  rcases liftDouble no free (by omega) w u act step with
    head|⟨_,_,_,_,_,_,_,_,lt,_,d⟩
  · have prep := preparePath head step
    obtain ⟨_,_,_,p,d,q,exit⟩ :=
      forcedFirst no free quiet (by omega) w (.right g h.active) active prep
    have y := exitActive exit (.right g h.active)
    have top := (peaks no free).1 (by omega) d y q
    obtain ⟨path,rfl,upper⟩ := unfoldPeak free (by omega) f top y
    exact ⟨prep,path,_,_,_,by omega,upper,y⟩
  exact (noUnarySquare no free quiet active (by omega) d).elim


/-- No unary-head or model assumption on v. -/
def Crossing (p v : Raw) (N : Nat) :=
  ∃ e l s i j k, i+j+k<N ∧ EvenWalk (p ⋄ v) e l i ∧
    Pass rule p v l s j ∧ l.length=s.length ∧ Tier v s k

theorem crossingInner (no : ¬Earn N) (free : ¬Encounter N)
    (live : Live rule a) (guard : SingleRightFilter.Guard b)
    (cost : i+j+k<N) (w : EvenWalk (.u ⋄ a ⋄ b ⋄ v) e s i)
    (p : Pass rule (.u ⋄ a ⋄ b) v s r j) (len : s.length=r.length)
    (t : Tier v r k) :
    ∃ o d c, d+c+1=j ∧ Pass rule b (a ⋄ v) (R v::s) o d ∧ s.length=o.length ∧
      Pass rule a v o r c ∧ ∃ l u, u<d ∧ EvenWalk (a ⋄ v) l o u := by
  obtain ⟨_,_,_,_,lt,g,act⟩ := t
  have a₀ := summit g act
  cases casesPass p with
  | step d => exact (stuckU d).elim
  | @inner _ _ _ _ mid _ _ _ f h =>
    have t₁ := (upper no (by omega) f (.right h a₀)).1
    rw [List.length_cons] at t₁
    have t₂ := (upper no (by omega) h a₀).1
    have ne : mid.length ≠ r.length+1 := fun hi => plainDead (plainOnPeak no free (by omega) h hi g act) live
    obtain ⟨_,_,_,le,v'⟩ :=
      locked no (by omega) guard f (.right h a₀) (by rw [List.length_cons];omega)
    exact ⟨_,_,_,rfl,f,by omega,h,_,_,le,v'⟩
  | @endBlock _ _ _ _ mid _ _ _ f h =>
    have t₁ := (upper no (by omega) f (along h a₀)).1
    have t₂ := walkUpper no (by omega) h a₀
    by_cases eq : mid.length=r.length
    · exact (free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,h,eq⟩,g,act⟩).elim
    have top := (peaks no free).1 (by omega) f (along h a₀) (by omega)
    exact (free ⟨_,_,_,_,_,_,_,_,by omega,w,.step fire top,along h a₀⟩).elim

theorem crossSelf (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (le : i+(j+k)<N) (h : DoubleZero x e l s r i j k m) (p : Pivot a b x s r k m)
    (live : Live rule a) :
    Reversal a x s k ∧ Crossing x (Q x) N ∧ Crossing a (Q x) N := by
  obtain ⟨c,z⟩ := pivotClock no (by omega) h
  have u := reversal no free quiet p c z (by omega)
  obtain ⟨_,_,_,hi,peak,act⟩ := u.high
  have tier : Tier (Q x) s k := ⟨_,_,_,_,hi,peak,act⟩
  refine ⟨u,⟨_,_,_,_,_,_,by omega,h.outer,h.first,h.left,tier⟩,?_⟩
  have head := p.head
  subst x
  obtain ⟨_,_,_,eq,_,len,g,_,_,lt,w⟩ := crossingInner no free live p.second
    (by omega) h.outer h.first h.left tier
  have := h.left
  exact ⟨_,_,_,_,_,_,by omega,w,g,by omega,tier⟩

end FrontierResearch.SingleLinked1215
