import FrontierResearch.SingleLinked1215Fork

/-! The second slot forces one more fold in either of the guarded configurations. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleRightFilter (Guard)

/-- Either hypothesis forces the first slot to pay again on the
inner route. There the receiver is dead, since it precedes a peak. -/
def Pays (p : Raw) := Guard p ∨ Live rule p

theorem paysStep (g : Pays p) (d : Step rule p q) : Pays q := by
  rcases g with g|⟨_,_,a⟩
  · left
    cases g with
    | k => exact (stuckK d).elim
    | u => exact (nu d).elim
    | name => cases d
    | left | right => exact (stuckU d).elim
    | step k y => cases SingleSuffix.unique k d;exact y
  obtain ⟨_,_,b⟩ := take d a
  exact .inr ⟨_,_,b⟩

theorem paysFirst (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (g : Pays (.u ⋄ a ⋄ b)) (f : Pass rule b y e s i)
    (len : e.length=s.length+1) (u : Peak x y s r j) (act : On rule x r m) : Pays a := by
  rcases g with g|l
  · cases g with
    | step d => exact (stuckU d).elim
    | left v => exact .inl v
    | right h => have := h f;exact False.elim (by omega)
  exact .inr ((livePair l).resolve_right (plainDead (plainOnPeak no free lt f len u act)))

theorem paysK : ¬Pays .k := by
  rintro (g|l)
  · cases g with | step d => cases d
  exact noK l

theorem paysU : ¬Pays .u := by
  rintro (g|l)
  · cases g with | step d => cases d
  exact noU l

theorem paysWalk (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (g : Pays p) (u : Pass rule p x e s i) (a : On rule x s m)
    (len : e.length=s.length+1) : ∃ l j, j<i ∧ EvenWalk x l s j := by
  induction i using Nat.strongRecOn generalizing p e with
  | ind i ih =>
    cases casesPass u with
    | step d f =>
      obtain ⟨_,_,lt,w⟩ := ih _ (by omega) (by omega) (paysStep g d) f len
      exact ⟨_,_,by omega,w⟩
    | k => exact (paysK g).elim
    | u => exact (paysU g).elim
    | one => apply False.elim;simp only [List.length_cons] at len;omega
    | inner f h =>
      have high := (upper no (by omega) f (.right h a)).1
      rw [List.length_cons] at high
      have low := (upper no (by omega) h a).1
      have bot := (peaks no free).1 (by omega) h a (by omega)
      have first := paysFirst no free (by omega) g f (by rw [List.length_cons];omega) bot a
      obtain ⟨_,_,lt,w⟩ := ih _ (by omega) (by omega) first h (by omega)
      exact ⟨_,_,by omega,w⟩
    | endBlock f w =>
      have high := (upper no (by omega) f (along w a)).1
      have low := walkUpper no (by omega) w a
      exact ⟨_,_,by omega,_,_,w,by omega⟩

/-- The new operand is the entire triple, not an unspecified
term reducing to it. The walk ends on the original output list. -/
theorem lockedFold (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (g : Pays p) (u : Pass rule p x (w::e) s i) (a : On rule x s m)
    (len : e.length=s.length) (wall : Wall t w) (clear : ¬Wall t (p ⋄ x ⋄ w)) :
    ∃ l j k, 0<j ∧ j+k=i ∧ Fold (R x) (p ⋄ x ⋄ w) e l j ∧ EvenWalk x l s k := by
  induction i using Nat.strongRecOn generalizing p e with
  | ind i ih =>
    cases casesPass u with
    | @step _ q _ _ _ _ d f =>
      have h := paysStep g d
      obtain ⟨_,_,_,_,cost,v,y⟩ := ih _ (by omega) (by omega) h f len
        (fun bad => clear (.step (.left (.left d)) bad))
      exact ⟨_,_,_,by omega,by omega,.step (.left (.left d)) v,y⟩
    | k => exact (paysK g).elim
    | u => exact (paysU g).elim
    | one => apply False.elim;simp only [List.length_cons] at len;omega
    | inner f h =>
      have high := (upper no (by omega) f (.right h a)).1
      simp only [List.length_cons] at high
      have l := (upper no (by omega) h a).1
      have top := (peaks no free).1 (by omega) f (.right h a)
        (by simp only [List.length_cons];omega)
      have bot := (peaks no free).1 (by omega) h a (by omega)
      have v := paysFirst no free (by omega) g f (by simp only [List.length_cons];omega) bot a
      obtain ⟨_,rfl,cut⟩ := cancel no free (by omega) top bot a wall
        (fun bad => clear (.step (.left fire) bad))
      rw [List.length_cons] at l high
      obtain ⟨_,_,_,_,cost,sub,follow⟩ := ih _ (by omega) (by omega)
        v h (by omega) (fun bad => clear (.step (.left fire) (foldWall cut bad)))
      exact ⟨_,_,_,by omega,by omega,.step (.left fire) (.join cut sub),follow⟩
    | endBlock f y =>
      have high := (upper no (by omega) f (along y a)).1
      rw [List.length_cons] at high
      have low := walkUpper no (by omega) y a
      have cert := (peaks no free).1 (by omega) f (along y a)
        (by rw [List.length_cons];omega)
      have top := (press no free (by omega) cert (along y a) wall).resolve_left
        (fun bad => clear (.step (.left fire) bad))
      exact ⟨_,_,_,by omega,by omega,.step (.left fire) top,⟨_,_,y,by omega⟩⟩

/-- Actual self-pass decomposition, in addition to its two cost comparisons. -/
structure Pivot (d b x : Raw) (s r : List Raw) (k m : Nat) : Prop where
  head : x=.u ⋄ d ⋄ b
  openFirst : ¬Guard d
  second : Pays b
  delay : Later rule (Q x) (R (d ⋄ x))
  before : Later rule (R x) (d ⋄ x)
  active : On rule x r m
  parts : ∃ l e i j c, i+j+1=k ∧ 0<c ∧ c≤i ∧
    Pass rule b (d ⋄ x) (R x::s) l i ∧ s.length=l.length ∧
    Pass rule d x l r j ∧ l.length=r.length ∧
    Fold (R (d ⋄ x)) (Q x) s e (c+1) ∧ EvenWalk (d ⋄ x) e l (i-c)

theorem pivotSelf (no : ¬Earn N) (free : ¬Encounter N) (le : k≤N)
    (self : Pass rule (.u ⋄ a ⋄ b) (.u ⋄ a ⋄ b) s r k)
    (right : s.length=r.length) (act : On rule (.u ⋄ a ⋄ b) r m)
    (c : ahead (.u ⋄ a ⋄ b) (.u ⋄ a ⋄ b)) (z : Live rule (R (.u ⋄ a ⋄ b)))
    (live : Live rule a) (guard : Pays b) : Pivot a b (.u ⋄ a ⋄ b) s r k m := by
  have q := Active.right self act
  obtain ⟨_,sp,eq⟩ := ((upper no (by omega) self act).2
    (Nat.le_of_eq right.symm)).2 c z
  have openFirst : ¬Guard a := fun g => SingleRightFilter.avoid sp (by omega) (.left g)
  obtain ⟨_,_,_,cost,f,g,_,fast⟩ := enterPair no (by omega) c z self right act
  have limit := (upper no (by omega) f (.right g act)).1
  rw [List.length_cons] at limit
  have bound := (upper no (by omega) g act).1
  have small : ∀ {s i}, i≤N → Pass rule a (.u ⋄ a ⋄ b) s r i → s.length ≠ r.length+1 :=
    fun n p l => maxDead no free n p act l fast z live
  have bad := small (by omega) g
  have clear : ¬Wall (.u ⋄ a ⋄ b) (b ⋄ (a ⋄ (.u ⋄ a ⋄ b)) ⋄ R (.u ⋄ a ⋄ b)) := fun w => mayEscape ⟨_,_,q⟩ fire (.base w)
  obtain ⟨_,_,_,pos,price,v,w⟩ :=
    lockedFold no free (by omega) guard f (.right g act) (by omega)
      (t:=.u ⋄ a ⋄ b) (.core (.feed .root)) clear
  have before : Later rule (R (.u ⋄ a ⋄ b)) (a ⋄ (.u ⋄ a ⋄ b)) :=
    below c ((upper no (by omega) f (.right g act)).2
      (by rw [List.length_cons];omega)).1
  have delay : Later rule (Q (.u ⋄ a ⋄ b)) (R (a ⋄ (.u ⋄ a ⋄ b))) :=
    SingleTimeBase.before fire (foldClock v)
  exact ⟨rfl,openFirst,guard,delay,before,act,_,_,_,_,_,cost.symm,pos,by omega,
    f,by omega,g,by omega,.step fire v,by rw [Nat.sub_eq_of_eq_add (Nat.add_comm _ _ |>.trans price).symm];exact w⟩


theorem pivot (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+(j+k)≤N) (h : DoubleZero (.u ⋄ a ⋄ b) e l s r i j k m)
    (live : Live rule a) (guard : Guard b) : Pivot a b (.u ⋄ a ⋄ b) s r k m := by
  have q := Active.right h.second h.act
  have u := Active.right h.first q
  have c : ahead (.u ⋄ a ⋄ b) (.u ⋄ a ⋄ b) := ((upper no (by omega) h.first q).2 (Nat.le_of_eq h.left.symm)).1
  have z : Live rule (R (.u ⋄ a ⋄ b)) := ⟨_,_,u⟩
  exact pivotSelf no free (by omega) h.second h.right h.act c z live (.inl guard)

theorem noPivotReturn (h : Pivot a b x s r k m) (w : ahead x x)
    (d : Shrink rule (a ⋄ x) x) : False := by
  have g : Later rule (Q x) (R x) := by
    intro e i u
    obtain ⟨_,_,l,v⟩ := h.delay u
    obtain ⟨_,_,k,y⟩ := preparedAfter (prepareR d) v
    exact ⟨_,_,by omega,y⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,v,_,f,z⟩ := h.parts
  have y := Active.right v h.active
  exact earlyExcludes g ⟨_,_,foldOn f
    (by obtain ⟨_,_,w,_⟩ := z;exact along w y)⟩ w

def Turning (a b x : Raw) (N : Nat) :=
  ∃ e l s r i j k m, i+(j+k)<N ∧ DoubleZero x e l s r i j k m ∧
    Pivot a b x s r k m ∧ ¬Shrink rule (a ⋄ x) x

theorem turn (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+(j+k)<N) (h : DoubleZero (.u ⋄ a ⋄ b) e l s r i j k m)
    (live : Live rule a) (guard : Guard b) :
    Turning a b (.u ⋄ a ⋄ b) N := by
  have u := pivot no free (by omega) h live guard
  have c : ahead (.u ⋄ a ⋄ b) (.u ⋄ a ⋄ b) :=
    ((upper no (by omega) h.first (.right h.second h.act)).2 (Nat.le_of_eq h.left.symm)).1
  exact ⟨_,_,_,_,_,_,_,_,le,h,u,noPivotReturn u c⟩

theorem turnJunction (h : Junction t x e s r l i j m k n) :
    ∃ d, Under (.u ⋄ d) t ∧ Live rule d ∧ Turning d t (.u ⋄ d ⋄ t) (i+j) := by
  obtain ⟨_,_,_,_,_,_,endr,live,_,_,_,_,_,_,lt,_,_,_,_,_,_,_,_,_,le,_,_,_,z⟩ :=
    secondJunction h
  exact ⟨_,endr,live,turn h.ordinary h.earlier (by omega) z live (peakGuard h.peak)⟩

theorem guardReceiver (t : Raw) : Guard (Q (.u ⋄ t)) := by
  apply Guard.right
  intro _ _ _ _ f
  cases casesPass f with
  | step s => exact (nu s).elim
  | one => simp only [List.length_cons]; omega

theorem turnLoss {f : Raw} {o : List Raw} {d u v : Nat}
    (h : Flat t e s r i j m k) (g : AtLoss t t a b f s l o r j d u v)
    (p : TakesEnd (a ⋄ t) (R t::l) o b u) :
    f=.u ∧ Turning t (Q (.u ⋄ t)) (R (.u ⋄ t)) (i+j) := by
  obtain ⟨eq,_,_,_,_,_,_,_,_,lt,_,z⟩ := lossPrice h g p
  exact ⟨eq,turn h.least h.earlier lt z ⟨_,_,h.act⟩ (guardReceiver t)⟩

/-- Both of these exclusions are outstanding hypotheses. -/
def SplitTest :=
  (∀ {t x e s r l i j m k n}, Junction t x e s r l i j m k n →
    Tip t l k (i+j) →
    (∀ d, Under (.u ⋄ d) t → Live rule d → ¬Turning d t (.u ⋄ d ⋄ t) (i+j))) ∧
  (∀ {t e s r i j m k}, Flat t e s r i j m k → ¬SplitFlat t s r i j m)

theorem noPaidPair (test : SplitTest) (N : Nat) : ¬Earn N := by
  apply noEvent _ N
  intro t e s r i j m k g _
  refine classified ?_ g (fun h => test.2 h (secondFlat h))
  intro _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨_,last,live,u⟩ := turnJunction h
  exact test.1 h (secondJunction h) _ last live u

theorem bySplit (test : SplitTest) :
    ¬ Complete (LastBlock.basis rule) := SingleRightFilter.fourth (noPaidPair test)

end FrontierResearch.SingleLinked1215
