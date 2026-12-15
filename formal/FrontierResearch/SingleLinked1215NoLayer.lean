import FrontierResearch.SingleLinked1215SoftNeutral

/-! The final comparison on two inputs. A terminal passage at the
second input would make its triple live. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

theorem deadCanon (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i<N) (h : Ready p t N) (dead : ¬Live rule (R v))
    (f : Pass rule p v e s i) (hi : e.length=s.length+1)
    (act : On rule v s m) : Canon p v e s i := by
  induction i using Nat.strongRecOn generalizing p e with
  | ind i ih =>
    cases casesPass f with
    | step d u => exact canonStep d (ih _ (by omega) (by omega) (readyStep h d) u hi)
    | k => exact ⟨_,_,.inl rfl,fun _ => .done,Nat.le_refl _,f⟩
    | u => exact ⟨_,_,.inr rfl,fun _ => .done,Nat.le_refl _,f⟩
    | one => apply False.elim; simp only [List.length_cons] at hi;omega
    | @inner c b _ _ _ _ _ _ y u =>
      have lim := (upper no (by omega) y (.right u act)).1
      rw [List.length_cons] at lim
      have low := (upper no (by omega) u act).1
      have peak := (peaks no free).1 (by omega) u act (by omega)
      have first := ih _ (by omega) (by omega) (readyInner no h) u (by omega)
      have safe := notPlainR (canonUnary first) ⟨_,_,act⟩
      obtain ⟨_,_,op,d,_,prim⟩ := uniform no free (by omega) y
        (by rw [List.length_cons];omega) peak act safe
      rcases op with rfl|rfl
      · cases passesK prim
        exact canonPair first d _
      have blocked : Wall t (.u ⋄ (c ⋄ t) ⋄ R t) := .u (.core (.feed .root))
      exact (h.clear fire (.base (pathWall (SingleSuffix.left (d _) _) blocked))).elim
    | endBlock _ w => exact (dead ⟨_,_,along w act⟩).elim

theorem noFedPass (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (le : n+i+k<N) (ready : Ready p t N) (form : KForm (R v)) (stop : NoMeet v r k N)
    (f : Pass rule p v e r i) (len : e.length=r.length) (act : On rule v r m)
    (src : Feed2 (p ⋄ v) e n) : False := by
  have dead := formDead form
  induction i using Nat.strongRecOn generalizing p e n with
  | ind i ih =>
    cases casesPass f with
    | step d g =>
      exact ih _ (by omega) (by omega) (readyStep ready d) g len (feedStep2 src (.left d))
    | k | one => simp only [List.length_cons] at len;omega
    | u => exact noFeedGuard no free (by omega) src (.right f act) .u
    | @inner c b _ _ mid _ _ _ u g =>
      have lim := (upper no (by omega) u (.right g act)).1
      rw [List.length_cons] at lim
      have low := (upper no (by omega) g act).1
      have first := readyInner no ready
      have start := feedStep2 src fire
      by_cases hi : mid.length=r.length+1
      · have peak := (peaks no free).1 (by omega) g act hi
        have model := deadCanon no free (by omega) first dead g hi act
        exact softNeutral no free quiet (l:=[]) (by omega)
          u (by rw [List.nil_append,List.length_cons];omega)
          (.one peak (canonUnary model)) act (.zero form) dead stop start
      have top := (peaks no free).1 (by omega) u (.right g act)
        (by rw [List.length_cons];omega)
      have fold := softPress no free (by omega) top (.right g act) (.zero form)
      exact ih _ (by omega) (by omega) first g (by omega) (deliver2 fold start)
    | endBlock _ w => exact dead ⟨_,_,along w act⟩

theorem noSecond : SecondTest := by
  intro x z N no free quiet h
  obtain ⟨_,_,_,_,_,_,_,cost,src,f,len,u,eq,a,c⟩ := h.data
  have form := shrinkK (prepareR (pack h.ret)) h.form
  have stop : NoMeet _ _ _ N := quietSecond no free quiet h (by omega) u eq a c
  exact noFedPass no free quiet cost h.ready form stop f len (.right u a) src

theorem noLayer : LayerTest := layersBySecond noSecond

end FrontierResearch.SingleLinked1215
