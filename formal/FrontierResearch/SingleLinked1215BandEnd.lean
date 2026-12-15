import FrontierResearch.SingleLinked1215LossGuard

/-! Apply one more operand at a terminal or a two-layer U. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)

/-- A first slot which strictly loses, after head steps. -/
def Slotted (p : Raw) :=
  ∃ y b x, Path rule p (.u ⋄ y ⋄ b) ∧
    (Path rule y (.k ⋄ x) ∨ Path rule y (.u ⋄ x))

theorem slotTerminal (no : ¬Earn N) (slot : Slotted v)
    (d : Path rule y (.k ⋄ v) ∨ Path rule y (.u ⋄ v))
    (f : Pass rule (R y) p e s i) (len : e.length=s.length)
    (free : ¬Encounter N) (lt : i+j<N) (h : Tier p s j)
    (live : Live rule v) : TakesEnd p e s (R y) i := by
  obtain ⟨_,_,_,head,op⟩ := slot
  have goal := h
  obtain ⟨_,_,_,_,cost,peak,act⟩ := h
  have on := summit peak act
  rcases d with d|d
  · apply endPast (pathStem d) f
    intro _ small u
    exact unaryTerminal no (by omega) head op u len on
  apply endPast (SingleSuffix.left d _) f
  intro _ small u
  cases casesPass u with
  | step st => exact (stuckU st).elim
  | @inner _ _ _ _ mid _ _ _ g b =>
    have hi := (upper no (by omega) g (.right b on)).1
    rw [List.length_cons] at hi
    have low := (upper no (by omega) b on).1
    have ne : mid.length ≠ s.length+1 := fun eq =>
      plainDead (plainOnPeak no free (by omega) b eq peak act) live
    have guard : Guard (Q y) := stepGuard (SingleSuffix.left d _)
      (.right (fun u => unaryLoses (.inr d) u))
    obtain ⟨_,_,price,w⟩ := paysWalk no free (by omega) (.inl guard)
      g (.right b on) (by rw [List.length_cons];omega)
    have term := unaryTerminal no (by omega) head op b (by omega) on
    rcases terminalChoice no free (by omega) term (by omega) on with top|⟨_,_,bound,w'⟩
    · exact (noEarlyWalk free (by omega) w top).elim
    exact (noEarlyWalk free (by omega) w' goal).elim
  | endBlock g b => exact .endBlock g b

/-- If the walk loses one, the new guard on the triple lets
us apply its maximal prefix to the first operand. -/
theorem slotEnd (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (lt : i+j+k<N) (head : Path rule p (.u ⋄ y ⋄ b))
    (d : Path rule y (.k ⋄ v) ∨ Path rule y (.u ⋄ v))
    (u : TakesEnd p (w::e) s q i) (len : (w::e).length=s.length)
    (h : Peak v p s r j) (tail : Tier v r k) : Guard (q ⋄ p ⋄ w) := by
  obtain ⟨_,a⟩ := tierOn tail
  have on := summit h a
  induction u with
  | step st _ ih => exact .step (.left (.left st)) (ih (by omega))
  | @endBlock _ _ mid _ _ f b =>
    have hi := (upper no (by omega) f (along b on)).1
    rw [List.length_cons] at hi len
    have low := walkUpper no (by omega) b on
    have ne : mid.length ≠ s.length := fun eq =>
      free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,b,eq⟩,h,a⟩
    have g := guardWalk no free quiet (by omega) head d b (by omega) h tail
    exact .step (.left fire) (maxGuard no free (by omega) f (by omega) (along b on) g)

/-- Terminal direction on an arbitrary band. The recorded top
element may have changed. The tail and its length are retained. -/
theorem wideTerminal {l' : List Raw} (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j+k<N) (u : TakesEnd v (l++w::e) s p i) (eq : (l++w::e).length=s.length)
    (g : Band t r v l' s j) (rel : SameTail l l') (tail : Tier t r k) :
    Guard (stack (p ⋄ v) l ⋄ w) := by
  obtain ⟨_,d⟩ := tierOn tail
  induction u with
  | step d' _ ih => exact .step (.left (stack_step (.left d') l)) (ih (by omega))
  | @endBlock _ _ mid _ _ f h =>
    apply Guard.step (.left (stack_step fire l))
    obtain ⟨_,un,_⟩ := bandUnary g
    have active := bandOn g d
    have high := (upper no (by omega) f (along h active)).1
    have low := walkUpper no (by omega) h active
    have ne : mid.length≠s.length := fun len => unaryNoWalk ⟨_,_,h,len⟩ active un
    obtain ⟨rfl,rfl⟩ := tripleLeft un h (by omega)
    have top := (peaks no free).1 (by omega) f (.left active) (by omega)
    cases g with
    | one v' =>
      cases rel
      exact applyGuard no free (by omega) top (.left active)
        (applyGuard no free (by omega) v' d (guardOnTier tail))
    | add cert _ g =>
      cases rel
      have first := offLeft no free (by omega) top cert g d
      exact applyGuard no free (by omega) first d (guardOnTier tail)

end FrontierResearch.SingleLinked1215
