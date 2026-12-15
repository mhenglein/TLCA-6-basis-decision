import FrontierResearch.SingleLinked1215LayerFeed

/-! The neutral landing alternatives without an incoming walk.
No uniformity of the original operator is asserted. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


def Arrival (p t : Raw) (e r : List Raw) (n m : Nat) :=
  (∃ s i k, i≤n ∧ Fold (.u ⋄ t) (p ⋄ t) e s i ∧ On rule (.u ⋄ t) s k) ∨
    Landing t (p ⋄ t) e r n m

theorem nextArrival (h : Fold (q ⋄ t) (p ⋄ t) e s i)
    (u : Arrival q t s r j m) : Arrival p t e r (i+j) m := by
  rcases u with ⟨_,_,_,le,v,a⟩|l
  · exact .inl ⟨_,_,_,by omega,.join h v,a⟩
  exact .inr (extendLanding h l)

theorem arrive (no : ¬Earn N) (free : ¬Encounter N) (calm : Calm t N)
    (lt : n<N) (v : Pass rule p t e r n) (act : On rule t r m)
    (len : e.length=r.length) (c : ahead p t)
    (z : Live rule (R t)) (h : Clear t p) : Arrival p t e r n m := by
  induction n using Nat.strongRecOn generalizing p e with
  | ind n ih =>
    cases casesPass v with
    | step d w =>
      have sub := ih _ (by omega) (by omega) w len (hasty c d) (clearNext h d)
      rw [Nat.add_comm]
      exact nextArrival (.step (.left d) .here) sub
    | k | one => apply False.elim;simp only [List.length_cons] at len;omega
    | u => exact .inl ⟨_,_,_,Nat.zero_le _,.here,.right v act⟩
    | @inner a b _ _ mid _ i j f g =>
      have coef := upper no (by omega) f (.right g act)
      have l := coef.1
      rw [List.length_cons] at l
      have k := (upper no (by omega) g act).1
      have fast : ahead a t := weaken (below c (coef.2 (by rw [List.length_cons];omega)).1)
      have un := noInnerWall no (by omega) h f (.right g act) (by omega)
      have clear : Clear t a := fun d u => un (.pre d u)
      by_cases eq : mid.length=e.length
      · have peak := (peaks no free).1 (by omega) f (.right g act)
          (by rw [List.length_cons];omega)
        have u := (press no free (by omega) peak (.right g act)
          (t:=t) (.core (.feed .root))).resolve_left (fun w => h fire (.base w))
        have sub := ih _ (by omega) (by omega) g (by omega) fast clear
        rw [Nat.add_right_comm]
        exact nextArrival (.step fire u) sub
      have can := uniformSquare no free (by omega) g act (by omega) fast z clear
      have peak := (peaks no free).1 (by omega) g act (by omega)
      have band := Band.one peak (canonUnary can)
      exact .inr (oneLanding fire (neutralBand no free calm (l:=[]) (by omega)
        f (by rw [List.nil_append,List.length_cons];omega) band act
        (.core (.feed .root)) (h fire) (quickStep c fire)))
    | endBlock f w =>
      have l := walkUpper no (by omega) w act
      have b := (upper no (by omega) f (along w act)).2 (by omega)
      exact (noLate c z (before fire b.1)).elim


open SingleArity renaming trans → chase
open SingleTimeBase renaming trans → combine

theorem keepForm (v : Shrink rule p q) (h : KForm p) : KForm q := by
  induction h generalizing q with
  | k =>
    cases v with
    | k => exact .k
    | step d => cases d
  | step d _ ih =>
    rcases sync d v with f|⟨_,s,f⟩
    · exact ih f
    exact .step s (ih f)
  | pair _ _ l r =>
    obtain ⟨_,_,rfl,x,y⟩ := twoU v
    exact .pair (l x) (r y)

theorem noFormBack (early : Later rule (R x) p) (live : Live rule p)
    (outer : Live rule (R x)) (form : KForm (R p))
    (v : Fold q p l e n) (ret : Path rule q x) : False := by
  rcases endFold v with ⟨path,_⟩|⟨_,_,_,_,d,_,u⟩
  · exact formDead (keepForm (prepareR (pack (chase path ret))) form) outer
  exact strictReverse early live
    (combine d (preparedAfter (prepareR (pack (chase u ret)))))

theorem noFormUnary (form : KForm (R p)) (live : Live rule x)
    (v : Fold (.u ⋄ x) p l e n) (a : On rule (.u ⋄ x) e m) : False := by
  rcases endFold v with ⟨path,_⟩|⟨_,_,_,_,_,w,d⟩
  · have shape := keepForm (prepareR (pack path)) form
    cases shape with
    | step st => exact stuckU st
    | pair h _ => exact formDead h live
  obtain ⟨_,g⟩ := countPath d e
  exact unaryNoWalk w (foldOn g a) (.inr d)

/-- A unary U triple reached from p. Either all steps were on the
head, or a maximal peak is already available on the original list. -/
theorem fromTriple (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (lt : i<N) (path : Path rule v (.u ⋄ x)) (live : Live rule x)
    (f : Fold (R v) p e s i) (on : On rule (R v) s m) :
    Path rule p (R v) ∨ Tier p e i := by
  rcases splitFold f with ⟨g,_⟩|⟨q,_,_,_,le,h,w,u⟩
  · exact .inl g
  obtain ⟨_,way⟩ := countPath u s
  have a := foldOn way on
  obtain ⟨_,_,_,pr,d,hi,ex⟩ :=
    forcedFirst no free quiet (by omega) w a live (preparePath u (prepareR (pack path)))
  have yes := exitActive ex a
  have top := (peaks no free).1 (by omega) d yes hi
  obtain ⟨_,_,b⟩ := unfoldPeak free (by omega) h top yes
  exact .inr ⟨_,_,_,_,by omega,b,yes⟩


def ExactTriple (p x : Raw) :=
  ∃ v, Path rule p (R v) ∧ Path rule v (.u ⋄ x)

theorem arriveForm (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (calm : Calm t N) (lt : i<N) (u : Pass rule p t e r i)
    (len : e.length=r.length) (a : On rule t r m)
    (early : Later rule (R t) (p ⋄ t)) (live : Live rule (R t)) (clear : Clear t p)
    (form : KForm (R (p ⋄ t))) :
    ExactTriple (p ⋄ t) t ∨ Tier (p ⋄ t) e i := by
  have alive : Live rule (p ⋄ t) := ⟨_,_,.right u a⟩
  rcases arrive no free calm lt u a len (weaken early) live clear with
    ⟨_,_,_,_,v,b⟩|v|⟨_,_,_,_,eq,h,g,b⟩
  · exact (noFormUnary form ⟨_,_,a⟩ v b).elim
  · exact (noFormBack early alive live form v .done).elim
  rcases h with d|d
  · exact (noFormBack early alive live form g
      (chase (SingleSuffix.left d _) (.more .k .done))).elim
  rcases fromTriple no free quiet (by omega) d ⟨_,_,a⟩ g b with path|tier
  · exact .inl ⟨_,path,d⟩
  obtain ⟨_,_,_,_,le,top,v⟩ := tier
  exact .inr ⟨_,_,_,_,by omega,top,v⟩

theorem alternative (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (h : SecondCase x z N) (lt : i<N)
    (u : Pass rule (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z) e r i) (len : e.length=r.length)
    (a : On rule (.u ⋄ x ⋄ z) r m) (clock : ahead (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z)) :
    ExactTriple (Q (.u ⋄ x ⋄ z)) (.u ⋄ x ⋄ z) ∨ Tier (Q (.u ⋄ x ⋄ z)) e i := by
  have live := h.ready.live
  have calm : Calm (.u ⋄ x ⋄ z) N := quiet lt u len a clock live
  obtain ⟨o,b,c,cost,f,g,_,fast⟩ := enterPair no (by omega) clock live u len a
  have upper₁ := (upper no (by omega) f (.right g a)).1
  rw [List.length_cons] at upper₁
  have upper₂ := (upper no (by omega) g a).1
  have ne : o.length ≠ r.length+1 := fun eq =>
    maxDead no free (by omega) g a eq fast live h.first
  have early : Later rule (R (.u ⋄ x ⋄ z)) (x ⋄ (.u ⋄ x ⋄ z)) := below clock ((upper no (by omega) f (.right g a)).2
    (by rw [List.length_cons];omega)).1
  rcases arriveForm no free quiet calm (by omega) g (by omega) a early live h.ready.clear
    h.form with ⟨_,d,path⟩|⟨_,_,_,_,bound,v,act⟩
  · exact .inl ⟨_,chase h.ret d,path⟩
  have top := (peaks no free).1 (by omega) f (summit v act)
    (by rw [List.length_cons];omega)
  have join := (peaks no free).2 (by omega) top v act
  exact .inr ⟨_,_,_,_,by omega,.step fire join,act⟩

end FrontierResearch.SingleLinked1215
