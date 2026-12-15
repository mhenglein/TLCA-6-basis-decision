import FrontierResearch.SingleLinked1215NoSource

/-! Excluding the two routes to a contact at a square with a triple head. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)
open SingleArity renaming trans → chase

theorem readyPath (h : Ready p t N) (d : Path rule p q) : Ready q t N := by
  induction d with
  | done => exact h
  | more st _ ih => exact ih (readyStep h st)

theorem exactHead (h : ExactTriple p x) :
    ∃ v, Path rule p (.u ⋄ x ⋄ Q v) ∧ Path rule v (.u ⋄ x) := by
  obtain ⟨_,f,g⟩ := h
  exact ⟨_,chase f (SingleSuffix.left g _),g⟩

theorem guardedSquare (h : Path rule v (.u ⋄ x)) : Guard (Q v) :=
  stepGuard (SingleSuffix.left h _) (.right (fun u => unaryLoses (.inr h) u))

/-- The preparation of a unary U triple from the last lift is
inconsistent with the two incoming walks of a maximal square. -/
theorem noFastTriple (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (calm : Calm t N) (live : Live rule x) (head : Path rule v (.u ⋄ x))
    (lt : i<N) (u : Pass rule (.u ⋄ x ⋄ Q v) t e s i)
    (len : e.length=s.length) (act : On rule t s m)
    (h : Ready (.u ⋄ x ⋄ Q v) t N) : False := by
  obtain ⟨o,b,c,cost,f,g,bound,fast⟩ :=
    enterPair no (by omega) h.early h.live u len act
  have hi := (upper no (by omega) f (.right g act)).1
  rw [List.length_cons] at hi
  have low := (upper no (by omega) g act).1
  have ne : o.length ≠ s.length+1 := fun eq =>
    maxDead no free (by omega) g act eq fast h.live live
  have early : Later rule (R t) (x ⋄ t) :=
    below h.early ((upper no (by omega) f (.right g act)).2 (by rw [List.length_cons];omega)).1
  have safe := noInnerWall no (by omega) h.clear f (.right g act) bound
  obtain ⟨_,_,_,_,_,cut,_⟩ := lockedFold no free (by omega) (.inl (guardedSquare head))
    f (.right g act) (by omega) (t:=t) (.core (.feed .root))
    (fun bad => h.clear fire (.base bad))
  have deep : Later rule (R t) (R (x ⋄ t)) := by
    intro _ _ a
    obtain ⟨_,_,le,on⟩ := h.early a
    obtain ⟨_,_,lt,b⟩ := before fire (foldClock cut) on
    exact ⟨_,_,by omega,b⟩
  apply twoVariable no free (by omega) f (by rw [List.length_cons];omega)
    (.right g act) head live
  intro _ _ _ _ price outer inner
  obtain ⟨_,prep⟩ := insideLast no free quiet calm (by omega) h.live live safe early deep
    inner g (by omega) act
  obtain ⟨_,_,_,_,eq,one,l₁,two,l₂⟩ :=
    twoWalks no free (by omega) outer inner (.right g act)
  exact noPreparedZeros no free quiet (by omega) one two l₁ l₂ (.right g act) ⟨_,_,act⟩ prep

theorem noOuterTriple (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule x) (shape : ExactTriple p x) (lp : Live rule p)
    (zero : BothZero (.u ⋄ p ⋄ z) r N) (act : On rule (.u ⋄ p ⋄ z) r m) : False := by
  obtain ⟨_,_,_,_,lt,f,l₁,g,l₂,_⟩ := zero
  have q := Active.right g act
  have c : ahead (.u ⋄ p ⋄ z) (.u ⋄ p ⋄ z) :=
    ((upper no (by omega) f q).2 (Nat.le_of_eq l₁.symm)).1
  have l : Live rule (R (.u ⋄ p ⋄ z)) := ⟨_,_,.right f q⟩
  have calm : Calm (.u ⋄ p ⋄ z) N := quiet (by omega) g l₂ act c l
  have ready : Ready (.u ⋄ p ⋄ z) (.u ⋄ p ⋄ z) N :=
    ⟨c,l,fun st => mayEscape ⟨_,_,q⟩ st,_,_,_,_,by omega,g,Nat.le_of_eq l₂.symm,act⟩
  obtain ⟨mid,_,_,cost,u,w,_,fast⟩ := enterPair no (by omega) c l g l₂ act
  have hi := (upper no (by omega) u (.right w act)).1
  rw [List.length_cons] at hi
  have low := (upper no (by omega) w act).1
  have ne : mid.length≠r.length+1 := fun eq => maxDead no free (by omega) w act eq fast l lp
  obtain ⟨_,d,path⟩ := exactHead shape
  obtain ⟨_,_,price,_,w'⟩ := dropCount d w
  exact noFastTriple no free quiet calm live path (by omega) w' (by omega) act
    (readyPath (readyInner no ready) d)


theorem noDeepTriple (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (live : Live rule x) (shape : ExactTriple p x) (ready : Ready x x N)
    (slot : Slotted v) (h : Deep p v s r k N) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cost,d,len,pass,on⟩ := h.data
  have bad : ¬Guard (p ⋄ v) := by
    obtain ⟨c,z⟩ := pivotClock no (by omega) d
    obtain ⟨_,sp,eq⟩ := ((upper no (by omega) d.second d.act).2
      (Nat.le_of_eq d.right.symm)).2 c z
    have := d.right
    exact SingleRightFilter.avoid sp (by omega)
  obtain ⟨_,path,_⟩ := exactHead shape
  obtain ⟨_,_,price,_,g⟩ := dropCount path pass
  have act := summit h.peak on
  cases casesPass g with
  | step st => exact stuckU st
  | @inner _ _ _ _ mid _ _ _ f u =>
    have hi := (upper no (by omega) f (.right u act)).1
    rw [List.length_cons] at hi
    have low := (upper no (by omega) u act).1
    have ne : mid.length≠s.length+1 := fun eq =>
      plainDead (plainOnPeak no free (by omega) u eq h.peak on) live
    have guard := neutralGuard no free quiet (by omega) ready slot u (by omega) h.peak on
    exact bad (stepGuard (SingleSuffix.left path _) (.step fire (maxGuard no free
      (by omega) f (by omega) (.right u act) guard)))
  | @endBlock _ _ _ _ mid _ _ _ f u =>
    have hi := (upper no (by omega) f (along u act)).1
    have low := walkUpper no (by omega) u act
    have ne : mid.length≠s.length := fun eq =>
      free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,u,eq⟩,h.peak,on⟩
    have top := (peaks no free).1 (by omega) f (along u act) (by omega)
    exact bad (stepGuard (SingleSuffix.left path _) (.step fire (peakGuard top)))

end FrontierResearch.SingleLinked1215
