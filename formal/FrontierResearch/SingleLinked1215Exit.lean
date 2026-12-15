import FrontierResearch.SingleLinked1215Journey

/-! A first exceptional contact must choose the left exit from the square. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}
variable {B : Raw} {D : List Raw}


open SingleRightFilter (Guard avoid)

theorem rightJourney (no : ¬Earn N) (le : i<N)
    (g : Stem p) (c : ahead p t) (live : Live rule (R t))
    (u : Pass rule p t e s i) (len : s.length=e.length+1) (act : On rule t s m)
    (shorter : Before t s i) (path : Under q p) :
    ∃ l j k, j+k=i ∧ Journey t q l p e j ∧ Pass rule q t l s k := by
  induction path generalizing e i with
  | here => exact ⟨_,_,_,Nat.zero_add _,.done,u⟩
  | step d _ ih =>
    obtain ⟨_,rfl,v⟩ := needed d u
    obtain ⟨_,_,_,b,f,h⟩ := ih (by omega) (stemStep g d) (hasty c d) v len
      (fun lt h => shorter (by omega) h)
    exact ⟨_,_,_,by omega,.step d f,h⟩
  | @inner a b _ ih =>
    have leaf := stemPair g
    cases casesPass u with
    | step d => exact (stuckU d).elim
    | @inner _ _ _ _ mid _ _ _ f d =>
      have bf := upper no (by omega) f (.right d act)
      have ba := upper no (by omega) d act
      have bnd := bf.1
      rw [List.length_cons] at bnd
      have ad := ba.1
      by_cases big : mid.length=s.length+1
      · obtain ⟨_,_,_,l,h⟩ := locked no (by omega) (stemGuard leaf) d act big
        exact (shorter (by omega) h).elim
      have slow : After rule _ _ := (bf.2 (by rw [List.length_cons];omega)).1
      have fast : ahead a t := weaken (below c slow)
      by_cases keep : s.length ≤ mid.length
      · obtain ⟨_,sp,k⟩ := (ba.2 keep).2 fast live
        exact (avoid sp (by omega) (stemGuard leaf)).elim
      obtain ⟨_,_,_,b,h,k⟩ := ih (by omega) leaf fast d (by omega)
        (fun lt h => shorter (by omega) h)
      exact ⟨_,_,_,by omega,.inner f (by omega) h,k⟩
    | @endBlock _ _ _ _ mid _ _ _ f walk =>
      have bf := upper no (by omega) f (along walk act)
      by_cases keep : mid.length ≤ e.length
      · have d : Later rule (.u ⋄ a ⋄ b ⋄ t) (R t) := before fire (bf.2 keep).1
        exact (noLate c live d).elim
      have lb := walkUpper no (by omega) walk act
      have := stepsCost f
      exact (shorter (by omega) ⟨_,_,walk,by omega⟩).elim

/-- The cutoff includes the earlier walk and following activation
certificate. A later activation of the final payload is free. -/
structure Meeting B D (t : Raw) (e s l : List Raw) (i j k n : Nat) : Prop where
  ordinary : ¬Earn (i+j)
  earlier : ¬Encounter (i+j)
  quiet : ¬Extra (i+j)
  earlyWalk : Before t s i
  walk : EvenWalk t e s i
  pending : Pending B D [] t s j
  pulse : Exceptional B D t s j
  move : Shift t e s l i k n

theorem meetingStem (h : Meeting B D t e s l i j k n) : Stem t :=
  pulseStem (pulsePending h.ordinary h.earlier h.quiet (by omega) h.pending (e:=s) rfl)

theorem meetingStrip (h : Meeting B D t e s l i j k n) (le : m<n+j)
    (v : Journey t q r t l m) (u : On rule (q ⋄ t) r N) :
    (SameAction q t ∧ l=r) ∨
    (LastZero (q ⋄ t) (Q t) l r ∧ ¬Guard (q ⋄ t)) := by
  obtain ⟨_,_,_,lt,w⟩ := h.move.next
  have b := h.move.price
  have pos := stepsCost h.move.pass
  obtain ⟨_,act⟩ := pendingOn h.pending
  have fresh := (neutralHead h.walk act).2
  obtain ⟨p,z⟩ := journeyStrip h.ordinary h.earlier (by omega)
    (fun d bad => fresh ⟨_,d,bad⟩) (fromWalk w) v u
  rcases z with z|z
  · exact .inl z
  have eq := zerosOf h.ordinary h.earlier (by omega) w z p u
  exact .inr ⟨z,zeroUnguarded h.ordinary (by omega) eq⟩

theorem pendingPositive (u : Pending B D l p e n) : 0<n := by
  induction u with
  | neutral f => have := stepsCost f;omega
  | applied _ ih => exact ih
  | prepaid _ _ ih => omega

theorem obstructLast (h : Meeting B D t e s l i j k n) (le : m<n+j)
    (v : Journey t (.u ⋄ q) r t l m) (u : On rule (.u ⋄ q ⋄ t) r N)
    (g : Guard q) : False := by
  rcases meetingStrip h le v u with ⟨a,_⟩|⟨_,f⟩
  · obtain ⟨_,act⟩ := pendingOn h.pending
    have := h.move.price
    obtain ⟨_,_,_,p,_⟩ := keepMax h.ordinary (by omega) h.move.pass
      (exitActive h.move.exit act) h.move.gain a
    have len := unaryLoses (y:=q) (.inr .done) p
    omega
  exact f (.left g)

theorem onlyPush (h : Meeting B D t e s l i j k n) : s=t::l ∧ n=0 := by
  obtain ⟨_,a⟩ := pendingOn h.pending
  have b := h.move.price
  have := stepsCost h.move.pass
  have pos := pendingPositive h.pending
  have live := walkLive h.walk a
  have sh : Before t s n :=
    fun _ w => h.earlyWalk (by omega) w
  have toEnd : ∀ {q}, Under q t → Pass rule t t l s n → s.length=l.length+1 →
      ∃ o d c, d+c=n ∧ Journey t q o t l d ∧ Pass rule q t o s c :=
    fun path u len => rightJourney h.ordinary (by omega) (meetingStem h) h.move.clock live
      u len a sh path
  generalize eq : n=n' at toEnd ⊢
  have x := h.move.exit
  rw [eq] at x
  generalize es : s=s' at toEnd x ⊢
  cases x with
  | push => exact ⟨rfl,rfl⟩
  | loss f len =>
    cases es
    rcases finalGuard h.pulse with ⟨_,p⟩|⟨_,p,g⟩
    · obtain ⟨_,_,_,_,_,u⟩ := toEnd p f len
      exact (excludes ⟨_,.done⟩ u).elim
    obtain ⟨_,_,_,cost,v,u⟩ := toEnd p f len
    exact (obstructLast h (by omega) v (.right u a) g).elim

end FrontierResearch.SingleLinked1215
