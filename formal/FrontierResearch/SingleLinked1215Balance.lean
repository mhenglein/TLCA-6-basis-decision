import FrontierResearch.SingleLinked1215Ending

/-! Follow the whole neutral passage to its actual loss of a unit.
This can be below the earlier comparison at the first disagreement. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

/-- The entire unspent suffix of a neutral passage. The last step
of the saved fold has already fired the indicated U node. -/
structure AtLoss (t p a b f : Raw) (e l s r : List Raw) (n d i j : Nat) : Prop where
  cost : n=d+(i+j)
  choice : f=.k ∨ f=.u
  uniform : Acts a f
  dead : ¬Live rule a
  fast : Later rule (R t) (a ⋄ t)
  clearHead : ¬Fence t (a ⋄ t) 0
  chain : LeftChain p a b
  stripped : Strip t p (.u ⋄ a ⋄ b) e l
  descent : Fold (b ⋄ (a ⋄ t) ⋄ R t) (p ⋄ t) e l d
  receiver : Pass rule b (a ⋄ t) (R t::l) s i
  finish : Pass rule a t s r j
  length : s.length=l.length+1
  top : s.length=r.length+1
  clear : ¬Wall t (b ⋄ (a ⋄ t) ⋄ R t)

def Balance (t p : Raw) (e r : List Raw) (n : Nat) :=
  (∃ s i, i≤n ∧ Fold (.u ⋄ t) (p ⋄ t) e s i ∧ ∃ m, On rule (.u ⋄ t) s m) ∨
  ∃ a b f l s d i j, AtLoss t p a b f e l s r n d i j

theorem locate (no : ¬Earn N) (free : ¬Encounter N)
    (lt : n≤N) (v : Pass rule p t e r n) (act : On rule t r m)
    (len : e.length=r.length) (c : ahead p t)
    (z : Live rule (R t)) (h : Clear t p) (src : Source (p ⋄ t) e k) : Balance t p e r n := by
  induction n using Nat.strongRecOn generalizing p e k with
  | ind n ih =>
    cases casesPass v with
    | step d w =>
      rcases ih _ (by omega) (by omega) w len (hasty c d) (clearNext h d)
          (moveSource src (.step (.left d) .here)) with
        ⟨_,_,le,u,act'⟩|⟨_,_,_,_,_,_,_,_,⟨cost,op,a,dead,delay,head,path,strip,u,recP,g,l,k,b⟩⟩
      · exact .inl ⟨_,_,by omega,.step (.left d) u,act'⟩
      exact .inr ⟨_,_,_,_,_,_,_,_,by omega,op,a,dead,delay,head,.step d path,stripStep strip d,
        .step (.left d) u,recP,g,l,k,b⟩
    | k | one =>
      apply False.elim
      simp only [List.length_cons] at len;omega
    | u => exact .inl ⟨_,_,Nat.zero_le _,.here,_,.right v act⟩
    | @inner a b _ _ mid _ _ _ recP g =>
      have coef := upper no (by omega) recP (.right g act)
      have l := coef.1
      rw [List.length_cons] at l
      have k := (upper no (by omega) g act).1
      have nonneg : mid.length≤e.length+1 := by omega
      have fast : ahead a t :=
        weaken (below c (coef.2 (by rw [List.length_cons];omega)).1)
      have un := noInnerWall no (by omega) h recP (.right g act) nonneg
      have clear : Clear t a := fun d u => un (.pre d u)
      have active : ¬Wall t (b ⋄ (a ⋄ t) ⋄ R t) := fun w => h fire (.base w)
      by_cases eq : mid.length=e.length
      · have peak := (peaks no free).1 (by omega) recP (.right g act)
          (by rw [List.length_cons];omega)
        have u := (press no free (by omega) peak (.right g act)
          (t:=t) (.core (.feed .root))).resolve_left active
        have atTop := moveSource src (.step fire .here)
        have price := pay no free (by omega) recP (.right g act) eq.symm
          (t:=t) (.core (.feed .root)) active atTop
        rcases ih _ (by omega) (by omega) g (by omega) fast clear (moveSource atTop u) with
          ⟨_,_,le,sl,act'⟩|⟨_,_,_,_,_,_,_,_,⟨cost,op,d,dead,delay,head,path,strip,sl,y,w,f,t',b'⟩⟩
        · exact .inl ⟨_,_,by omega,.step fire (.join u sl),act'⟩
        exact .inr ⟨_,_,_,_,_,_,_,_,by omega,op,d,dead,delay,head,.inner path,stripInner strip u price,
          .step fire (.join u sl),y,w,f,t',b'⟩
      obtain ⟨_,_,op,d,_⟩ := uniformSquare no free (by omega) g act (by omega) fast z clear
      have dead := maxDead no free (by omega) g act (by omega) fast z
      have delay : Later rule (R t) (a ⋄ t) := below c (coef.2 (by rw [List.length_cons];omega)).1
      exact .inr ⟨_,_,_,_,_,_,_,_,by omega,op,d,dead,delay,un,.root,.inl ⟨.here,rfl⟩,.step fire .here,
        recP,g,by omega,by omega,active⟩
    | endBlock f w =>
      have l := walkUpper no (by omega) w act
      have b := (upper no (by omega) f (along w act)).2 (by omega)
      exact (noLate c z (before fire b.1)).elim


theorem unaryNoWalk (v : EvenWalk x e s i) (a : On rule x s m)
    (d : Path rule x (.k ⋄ t) ∨ Path rule x (.u ⋄ t)) : False := by
  rcases d with d|d
  · obtain ⟨_,_,w,g,_⟩ := shortEven (pack d) v (sameList _ _)
    obtain ⟨_,_,u⟩ := shortAct (pack d) a g
    obtain ⟨⟨_,_,path⟩,_⟩ := neutralHead w u
    cases path with | more s => exact stuckK s
  obtain ⟨_,_,w,g,_⟩ := shortEven (pack d) v (sameList _ _)
  obtain ⟨_,_,u⟩ := shortAct (pack d) a g
  obtain ⟨⟨_,_,path⟩,_⟩ := neutralHead w u
  cases path with | more s => exact nu s

theorem balanceFlat (h : Flat t e s r i j m k) :
    ∃ a b f l o d u v, AtLoss t t a b f s l o r j d u v := by
  have w := Active.right h.outer (.right h.inner h.act)
  have clear : Clear t t := fun d => mayEscape ⟨_,_,.right h.inner h.act⟩ d
  obtain ⟨_,_,_,_,p⟩ := h.direct
  rcases locate h.least h.earlier (by omega) h.inner h.act h.equal h.clock
      ⟨_,_,w⟩ clear (fromWalk p) with ⟨_,_,_,g,_,act⟩|u
  · obtain ⟨_,_,_,_,v,q⟩ := downstream g p
    obtain ⟨_,_,y⟩ := shortAct (same _ _) act q
    exact (unaryNoWalk v y (.inr .done)).elim
  exact u

variable {f : Raw} {o : List Raw} {d u v : Nat}

theorem lossShape (g : AtLoss t p a b f e l o r n d u v) :
    Unary a t := by
  have h := g.uniform t
  rcases g.choice with z|z
  · rw [z] at h;exact .inl h
  rw [z] at h;exact .inr h

/-- If the receiver is terminal after some head steps, its input's
triple must become the target of an additional fold. -/
inductive TakesEnd (x : Raw) (e s : List Raw) : Raw → Nat → Prop
  | step {p q : Raw} {n : Nat} : Step rule p q → TakesEnd x e s q n →
      TakesEnd x e s p (n+1)
  | endBlock {a b : Raw} {l : List Raw} {i j : Nat} :
      Pass rule (b ⋄ (a ⋄ x)) (R x) e l i → Walk rule a b x tri thd l s j →
      TakesEnd x e s (.u ⋄ a ⋄ b) (i+j+1)

theorem exposedTriple (no : ¬Earn N) (free : ¬Encounter N)
    (p : TakesEnd x (R t::l) o b u) (le : u≤N) (len : o.length=l.length+1)
    (act : On rule x o m) (un : Path rule x (.k ⋄ t) ∨ Path rule x (.u ⋄ t))
    (clear : ¬Wall t (b ⋄ x ⋄ R t)) :
    ∃ l' n c d j', n+j'=u ∧ Fold (R x) (b ⋄ x ⋄ R t) l l' n ∧
      Walk rule c d x tri thd l' o j' := by
  induction p with
  | step d _ ih =>
    have st := Step.left (Step.left d (r:=x)) (r:=R t)
    obtain ⟨_,_,_,_,_,eq,h,g⟩ := ih (by omega) (fun y => clear (.step st y))
    exact ⟨_,_,_,_,_,by omega,.step st h,g⟩
  | @endBlock c b' l' i' j' v' w =>
    have lbound := walkUpper no (by omega) w act
    have ub := (upper no (by omega) v' (along w act)).1
    rw [List.length_cons] at ub
    have low : l'.length<o.length := Nat.lt_of_le_of_ne lbound
      (fun eq => unaryNoWalk ⟨_,_,w,eq⟩ act un)
    have peak := (peaks no free).1 (by omega) v' (along w act)
      (by rw [List.length_cons];omega)
    have fold := (press no free (by omega) peak (along w act)
      (t:=t) (.core (.feed .root))).resolve_left (fun f => clear (.step (.left fire) f))
    exact ⟨_,_,_,_,_,by omega,.step (.left fire) fold,w⟩

theorem lossEnd (h : Flat t e s r i j m k)
    (g : AtLoss t t a b f s l o r j d u v)
    (p : TakesEnd (a ⋄ t) (R t::l) o b u) :
    ∃ l' n c d j', n+(j'+v)=j ∧ Fold (R (a ⋄ t)) (Q t) s l' n ∧
       Walk rule c d (a ⋄ t) tri thd l' o j' := by
  have cost := g.cost
  obtain ⟨_,_,_,_,_,eq,p',w⟩ := exposedTriple h.least h.earlier p
    (by omega) g.length (.right g.finish h.act) (lossShape g) g.clear
  exact ⟨_,_,_,_,_,by omega,.join g.descent p',w⟩


theorem preparePath (d : Path rule p q) (f : Shrink rule q w) : Shrink rule p w := by
  induction d with
  | done => exact f
  | more s _ ih => exact .step s (ih f)

/-- Two neutral walks with no loss or gain on either inner pass. -/
structure DoubleZero (x : Raw) (e l s r : List Raw) (i j k m : Nat) : Prop where
  outer : EvenWalk (R x) e l i
  first : Pass rule x (Q x) l s j
  second : Pass rule x x s r k
  left : l.length=s.length
  right : s.length=r.length
  act : On rule x r m

theorem foldPrice (h : Flat t e s r i j m k)
    (chain : Fold x (Q t) s l n) (le : n≤j) (act : On rule x l d)
    (missing : ¬Path rule (Q t) x) (prep : Shrink rule x p) :
    ∃ start a b c u v w y, u+(v+w)<i+n ∧ y≤d ∧ DoubleZero p start a b c u v w y := by
  obtain ⟨_,_,_,lt,original⟩ := h.direct
  rcases splitFold chain with ⟨path,_⟩|⟨_,_,_,_,bound,f,inner,path⟩
  · exact (missing path).elim
  obtain ⟨_,_,_,len,outer,g⟩ := downstream f original
  have z := preparePath path prep
  obtain ⟨_,_,outer',g',b⟩ := shortEven (prepareR z) outer (sameList _ _)
  obtain ⟨_,_,mid,a,b'⟩ := shortEven (same _ _) inner g
  obtain ⟨_,_,mid',a',b''⟩ := shortEven z mid g'
  obtain ⟨_,l',act'⟩ := shortAct prep act a
  obtain ⟨_,l'',act''⟩ := shortAct (same _ _) act' a'
  obtain ⟨_,_,_,_,eq,first,left,second,right⟩ :=
    twoWalks h.least h.earlier (by omega) outer' mid' act''
  exact ⟨_,_,_,_,_,_,_,_,by omega,by omega,outer',first,second,left,right,act''⟩

theorem lossPrice (h : Flat t e s r i j m k)
    (g : AtLoss t t a b f s l o r j d u v)
    (p : TakesEnd (a ⋄ t) (R t::l) o b u) :
    f=.u ∧ ∃ start a' b' c u' v' w' y, u'+(v'+w')<i+j ∧ y≤j+m ∧
      DoubleZero (R (.u ⋄ t)) start a' b' c u' v' w' y := by
  obtain ⟨_,_,_,_,_,eq,chain,w⟩ := lossEnd h g p
  have path := g.uniform t
  rcases g.choice with rfl|rfl
  · exact (backK h chain path).elim
  have missing : ¬Path rule (Q t) (R (a ⋄ t)) :=
    fun y => noLane h (pathLane y (liftLane h.least .root path))
  obtain ⟨_,_,_,_,_,_,_,_,lt,le,dbl⟩ := foldPrice h chain (by omega)
    (along w (.right g.finish h.act)) missing (prepareR (pack path))
  exact ⟨rfl,_,_,_,_,_,_,_,_,by omega,by omega,dbl⟩

end FrontierResearch.SingleLinked1215
