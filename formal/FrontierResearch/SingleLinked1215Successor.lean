import FrontierResearch.SingleLinked1215Uniform

/-! A second square must activate before the original triple. This
restricts how the argument can reappear in the first slot of a U head. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleTimeBase renaming trans → passAlong

theorem noSame (no : ¬Earn N) (free : ¬Encounter N) (b : j≤N)
    (u : Pass rule t t s r j) (a : On rule t r m) (hi : s.length=r.length+1) : False := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    apply level no free u b ⟨_,_,a⟩ hi a
    rintro ⟨later,_,_,lt,w⟩
    have z : Live rule (Q t) := ⟨_,_,.right u a⟩
    rcases gateCases no (by omega) w a with
      ⟨_,_,_,rfl,f,l,exit⟩|⟨_,_,_,rfl,f,l,v,_⟩|⟨_,_,_,rfl,_,_,v,e⟩
    · have early := (upper no (by omega) f (exitActive exit a)).2 (by omega)
      exact earlyExcludes later z early.1
    · have early := (upper no (by omega) f (.right v a)).2 (by omega)
      exact earlyExcludes later z early.1
    exact ih _ (by omega) (by omega) v e

/-- Every activated neutral walk enters the square at nonnegative
gain. The pass exiting the square, if any, may lose one. -/
theorem enters (no : ¬Earn N) (free : ¬Encounter N)
    (b : n≤N) (w : EvenWalk t e r n) (a : On rule t r m) :
    ∃ s i, i≤n ∧ Pass rule t (Q t) e s i ∧ s.length≤e.length ∧
      (r=t::s ∨ ∃ j, i+j=n ∧ Pass rule t t s r j ∧ r.length≤s.length+1) := by
  rcases gateCases no b w a with
    ⟨_,_,_,rfl,f,l,exit⟩|⟨_,_,_,rfl,f,l,v,g⟩|⟨_,_,_,rfl,_,_,v,g⟩
  · refine ⟨_,_,by omega,f,by omega,?_⟩
    cases exit with
    | push => exact .inl rfl
    | loss v h => exact .inr ⟨_,rfl,v,by omega⟩
  · exact ⟨_,_,by omega,f,by omega,.inr ⟨_,rfl,v,by omega⟩⟩
  exact (noSame no free (by omega) v a g).elim

theorem evenAhead (no : ¬Earn N) (free : ¬Encounter N)
    (b : n≤N) (w : EvenWalk t e r n) (a : On rule t r m) : ahead t t := by
  obtain ⟨_,_,lt,f,hi,g⟩ := enters no free b w a
  rcases g with rfl|⟨_,_,v,_⟩
  · exact ((upper no (by omega) f (.left a)).2 hi).1
  exact ((upper no (by omega) f (.right v a)).2 hi).1

theorem pathAfter (u : Path rule p q) : After rule p q := by
  induction u with
  | done => exact refl
  | more d _ ih => exact weaken (before d ih)

theorem strictReverse (u : Later rule p x) (v : Live rule x) : ¬After rule x p := by
  intro h
  apply no_loop _ v
  intro e i a
  obtain ⟨_,_,le,r⟩ := h a
  obtain ⟨_,_,lt,g⟩ := u r
  exact ⟨_,_,Nat.lt_of_lt_of_le lt le,g⟩

end FrontierResearch.SingleLinked1215
