import SingleLinked1215UniformEnd

/-! Exclude the ordinary junction. Only the exceptional contact from the three tests remains. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- Look at the actual neutral pass with a peak on the operand.
For a uniformly ended operator one more peak is forced at its root. -/
theorem regularTier {c d f : Raw}
    (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (le : i+j<N) (v : Pass rule p x e s i) (eq : e.length=s.length)
    (w : Peak y x s r j) (act : On rule y r m) (live : Live rule p)
    (same : SameAction (.u ⋄ c ⋄ d) p) (op : f=.k ∨ f=.u) (model : Acts c f)
    (receiver : Live rule d) : Tier (p ⋄ x) e (i+j) := by
  have a := summit w act
  induction same generalizing i e with
  | step st _ ih =>
    obtain ⟨_,rfl,g⟩ := needed st v
    obtain ⟨_,_,u⟩ := live
    obtain ⟨_,_,h⟩ := take st u
    obtain ⟨_,_,_,_,b,k,t⟩ := ih (by omega) g eq ⟨_,_,h⟩
    exact ⟨_,_,_,_,by omega,.step (.left st) k,t⟩
  | @inner a' b' k dead _ ih =>
    cases casesPass v with
    | step st => exact (stuckU st).elim
    | @inner _ _ _ _ mid _ _ _ g h =>
      have upperF := (upper no (by omega) g (.right h a)).1
      rw [List.length_cons] at upperF
      have upperH := (upper no (by omega) h a).1
      have first := (livePair live).resolve_right dead
      have ne : mid.length≠s.length+1 :=
        fun hi => plainDead (plainOnPeak no free (by omega) h hi w act) first
      obtain ⟨_,_,_,_,bound,v',a''⟩ := ih (by omega) h (by omega) first
      have peak := (peaks no free).1 (by omega) g (summit v' a'')
        (by rw [List.length_cons];omega)
      have joined := (peaks no free).2 (by omega) peak v' a''
      exact ⟨_,_,_,_,by omega,.step fire joined,a''⟩
    | endBlock g _ => exact (excludes ⟨_,k _⟩ g).elim
  | here =>
    cases casesPass v with
    | step st => exact (stuckU st).elim
    | @inner _ _ _ _ mid _ _ _ g h =>
      have upperF := (upper no (by omega) g (.right h a)).1
      rw [List.length_cons] at upperF
      have upperH := (upper no (by omega) h a).1
      have un : Unary c x := by
        rcases op with rfl|rfl
        · exact .inl (model _)
        exact .inr (model _)
      have hi : mid.length=s.length+1 := by
        by_cases b : mid.length=s.length+1
        · exact b
        apply False.elim
        apply level no free g (by omega) receiver (by rw [List.length_cons];omega) (.right h a)
        rintro ⟨_,_,_,_,y'⟩
        exact unaryNoWalk y' (.right h a) un
      have cert := (peaks no free).1 (by omega) h a hi
      have seq := stretch no free quiet (by omega) g (by rw [List.length_cons];omega)
        (.one cert un) (.next w (.stop act)) receiver
      obtain ⟨_,_,_,_,cost,g',a'⟩ := seriesTier (seriesDrop no free (by omega) seq)
      exact ⟨_,_,_,_,by omega,.step fire g',a'⟩
    | @endBlock _ _ _ _ mid _ _ _ g h =>
      have a' := (upper no (by omega) g (along h a)).1
      have b := walkUpper no (by omega) h a
      by_cases equal : mid.length=s.length
      · exact (free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,h,equal⟩,w,act⟩).elim
      have top := (peaks no free).1 (by omega) g (along h a) (by omega)
      exact ⟨_,_,_,_,by omega,.step fire top,along h a⟩

theorem noCross (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (live : Live rule p) (end' : UniformEnd p) (hit : Crossing p x N) : False := by
  obtain ⟨_,_,_,same,op,acts,_,rec'⟩ := end'
  obtain ⟨_,_,_,_,_,_,lt,walk,v,len,_,_,_,_,le,w,a⟩ := hit
  exact noEarlyWalk free (by omega) walk
    (regularTier no free quiet (by omega) v len w a live same op acts rec')

theorem noTurning (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (live : Live rule a) (h : Turning a b x N) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,le,d,p,_⟩ := h
  obtain ⟨c,z⟩ := pivotClock no (by omega) d
  have un := forceUniform no free quiet p c z (by omega) live
  exact noCross no free quiet live un (crossSelf no free quiet le d p live).2.2

theorem noJunctionQuiet (h : Junction t x e s r l i j m k n) (quiet : ¬Contact (i+j)) :
    False := by
  obtain ⟨_,_,live,v⟩ := turnJunction h
  exact noTurning h.ordinary h.earlier quiet live v


def CornerTest :=
  ∀ {t e l i j k}, Meeting t e (t::l) l i j k 0 → ∀ y v x, ¬Corner t y v x l j

theorem onlyCorner (test : CornerTest) : ThreeTests where
  regular h quiet _ _ _ _ _ := noJunctionQuiet h quiet
  flat h quiet _ := notFlat h quiet
  special := test

theorem byCorner (test : CornerTest) : ∀ N, ¬Earn N := threeExclude (onlyCorner test)

theorem closedByCorner (test : CornerTest) : ¬Complete (LastBlock.basis rule) :=
  SingleRightFilter.fourth (byCorner test)

end FrontierResearch.SingleLinked1215
